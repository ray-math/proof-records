#!/usr/bin/env python3
"""Certificate checks for arbitrarily long extremal abelian-square-free words
over four letters.  See proof.md for the argument these checks support.

Checks:
 1. Internal insertion rigidity for Keranen's 85-morphism (witness <= 14).
 2. Boundary-block insertion checks and cap checks.
 3. Finite-automaton exclusion of abelian squares crossing the left cap,
    the right cap (via reversal), and spanning the whole core.
"""
from collections import deque

GA = "abcacdcbcdcadcdbdabacabadbabcbdbcbacbcdcacbabdabacadcbcdcacdbcbacbcdcacdcbdcdadbdcbca"
assert len(GA) == 85
_perm = str.maketrans("abcd", "bcda")
IMGS = {"a": GA}
for _ch in "bcd":
    IMGS[_ch] = IMGS[chr(ord(_ch) - 1)].translate(_perm)
L = "dcdacdbcbacbcdacabadb"
R = "bcdbdabcdacabcadbcbdbca"

# ---------- basic word checks ----------
def pref(w):
    p = [[0] * 4]
    for ch in w:
        q = p[-1][:]
        q[ord(ch) - 97] += 1
        p.append(q)
    return p

def wit_len(w, pos, maxlen=None):
    """Shortest abelian square in w containing position pos, or None."""
    p, n = pref(w), len(w)
    for t in range(1, n // 2 + 1):
        if maxlen and 2 * t > maxlen:
            break
        for i in range(max(0, pos - 2 * t + 1), min(pos, n - 2 * t) + 1):
            if all(p[i + t][k] - p[i][k] == p[i + 2 * t][k] - p[i + t][k]
                   for k in range(4)):
                return 2 * t
    return None

def free(w):
    p, n = pref(w), len(w)
    for t in range(1, n // 2 + 1):
        for i in range(n - 2 * t + 1):
            if all(p[i + t][k] - p[i][k] == p[i + 2 * t][k] - p[i + t][k]
                   for k in range(4)):
                return False
    return True

def blocked(w, pos, x, maxlen=None):
    return wit_len(w[:pos] + x + w[pos:], pos, maxlen) is not None

def finite_checks():
    # 1. internal blocks: every insertion into the middle block of any
    #    triple of blocks with distinct adjacent parent letters
    maxwit = 0
    for alpha in "abcd":
        for beta in "abcd":
            if beta == alpha:
                continue
            for gamma in "abcd":
                if gamma == beta:
                    continue
                ctx = IMGS[alpha] + IMGS[beta] + IMGS[gamma]
                for p in range(86):
                    for x in "abcd":
                        wl = wit_len(ctx[:85 + p] + x + ctx[85 + p:], 85 + p, 14)
                        assert wl is not None, (alpha, beta, gamma, p, x)
                        maxwit = max(maxwit, wl)
    print("internal triple: all blocked, max shortest witness", maxwit)
    # 2. first block (parent starts ab) insertions at p>=1
    ctx = IMGS["a"] + IMGS["b"]
    bad = [(p, x) for p in range(1, 86) for x in "abcd"
           if not blocked(ctx, p, x)]
    assert not bad, bad
    print("first block p>=1: all blocked")
    # 3. last block (parent ends ca): only (83,'a') and appends unblocked
    ctx = IMGS["c"] + IMGS["a"]
    bad = [(p, x) for p in range(86) for x in "abcd"
           if not blocked(ctx, 85 + p, x)]
    assert bad == [(83, "a"), (85, "b"), (85, "c"), (85, "d")], bad
    ctx2 = ctx + R
    assert all(blocked(ctx2, 85 + 83, x) for x in "abcd")
    print("last block: only appends unblocked without R; p=83 blocked with R")
    # 4. caps
    left_ctx = L + GA[:40]
    assert free(left_ctx)
    assert all(blocked(left_ctx, p, x)
               for p in range(len(L) + 1) for x in "abcd")
    suf = (IMGS["c"] + IMGS["a"])[-40:]
    right_ctx = suf + R
    assert free(right_ctx)
    assert all(blocked(right_ctx, p, x)
               for p in range(len(suf), len(right_ctx) + 1) for x in "abcd")
    print("caps: contexts free, cap/junction insertions blocked")

# ---------- discrepancy functionals ----------
W = {"a": (1, 0), "b": (0, 1), "c": (-1, 0), "d": (0, -1)}
CHI = {"a": 1, "b": -1, "c": 1, "d": -1}
LAM = (-8, 3)  # psi-eigenvalue, |LAM|^2 = 73

def add(p, q): return (p[0] + q[0], p[1] + q[1])
def sub(p, q): return (p[0] - q[0], p[1] - q[1])
def mul(p, q): return (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
def psi(word):
    s = (0, 0)
    for ch in word:
        s = add(s, W[ch])
    return s
def chi(word):
    return sum(CHI[ch] for ch in word)
def div_lam(p):
    q = mul(p, (-8, -3))
    if q[0] % 73 or q[1] % 73:
        return None
    return (q[0] // 73, q[1] // 73)

def make_E(imgs):
    E, C = {}, {}
    for a in "abcd":
        s, t = (0, 0), 0
        E[(0, a)], C[(0, a)] = s, 0
        for r, ch in enumerate(imgs[a], 1):
            s, t = add(s, W[ch]), t + CHI[ch]
            E[(r, a)], C[(r, a)] = s, t
    return E, C

def check_eigen(imgs):
    for a in "abcd":
        assert psi(imgs[a]) == mul(LAM, W[a])
        assert chi(imgs[a]) == 7 * CHI[a]

def left_crossing(cap, imgs):
    """Initial configurations of a square crossing cap|core with half t>s.
    Empty list = no such square (see proof.md)."""
    check_eigen(imgs)
    E, C = make_E(imgs)
    max_delta = max((d[0] ** 2 + d[1] ** 2) ** 0.5
                    for d in [sub((2 * E[(r, a)][0], 2 * E[(r, a)][1]),
                                  E[(r2, b)])
                              for r in range(86) for a in "abcd"
                              for r2 in range(86) for b in "abcd"])
    max_dchi = max(abs(2 * C[(r, a)] - C[(r2, b)])
                   for r in range(86) for a in "abcd"
                   for r2 in range(86) for b in "abcd")
    max_T = max((psi(cap[-s:])[0] ** 2 + psi(cap[-s:])[1] ** 2) ** 0.5
                for s in range(1, len(cap) + 1))
    max_TX = max(abs(chi(cap[-s:])) for s in range(1, len(cap) + 1))
    # bound: |V| <= (max_T + max_delta)/|LAM|, |X| <= (max_TX+max_dchi)/7
    BND = 8
    assert (max_T + max_delta) / 73 ** 0.5 <= BND
    assert (max_TX + max_dchi) / 7 <= BND
    # child bound propagates: |V'| <= (BND+max_delta)/|LAM| <= BND etc.
    assert (BND + max_delta) / 73 ** 0.5 <= BND
    assert (BND + max_dchi) / 7 <= BND
    core_pref = imgs["a"]
    bases = set()
    for c in range(3):
        V = (sub((0, 0), psi(core_pref[:c])), -chi(core_pref[:c]))
        bases.add((c, V, core_pref[0], core_pref[c]))
    seen, dq = set(bases), deque(bases)
    while dq:
        c2, (V2, X2), A2, B2 = dq.popleft()
        for rq in range(85):
            for c in range(3):
                if (2 * rq + c) // 85 != c2:
                    continue
                r2 = (2 * rq + c) % 85
                A, B = imgs[A2][rq], imgs[B2][r2]
                delta = sub((2 * E[(rq, A2)][0], 2 * E[(rq, A2)][1]),
                            E[(r2, B2)])
                V = add(mul(LAM, V2), delta)
                X = 7 * X2 + (2 * C[(rq, A2)] - C[(r2, B2)])
                if abs(V[0]) > BND or abs(V[1]) > BND or abs(X) > BND:
                    continue
                node = (c, (V, X), A, B)
                if node not in seen:
                    seen.add(node)
                    dq.append(node)
    sols = []
    for s in range(1, len(cap) + 1):
        T, TX = sub((0, 0), psi(cap[-s:])), -chi(cap[-s:])
        for r in range(85):
            carry, rp = (2 * r + s) // 85, (2 * r + s) % 85
            for A in "abcd":
                for B in "abcd":
                    delta = sub((2 * E[(r, A)][0], 2 * E[(r, A)][1]),
                                E[(rp, B)])
                    V = div_lam(sub(T, delta))
                    if V is None:
                        continue
                    dx = 2 * C[(r, A)] - C[(rp, B)]
                    if (TX - dx) % 7:
                        continue
                    X = (TX - dx) // 7
                    if (carry, (V, X), A, B) in seen:
                        sols.append((s, r, carry, V, X, A, B))
    print(f"left crossing cap={cap}: nodes={len(seen)} sols={sols}")
    return sols

def spanning():
    """Squares starting in L and ending in R (spanning the whole core),
    for core length 85^m, m>=1.  Empty = none."""
    check_eigen(IMGS)
    E, C = make_E(IMGS)
    bases = set()
    for d, u in [(-1, 0), (1, 1)]:
        bases.add(((2 * u - 1, 0), 2 * u - 1, "a", d))
    BND = 10
    seen, dq = set(bases), deque(bases)
    while dq:
        G2, H2, A2, k = dq.popleft()
        for d in range(-20, 23):
            if (d - 85 * k) % 2:
                continue
            r = (d - 85 * k) // 2
            if not 0 <= r < 85:
                continue
            for rq in range(85):
                A = IMGS[A2][rq]
                G = add(mul(LAM, G2), (2 * E[(r, A)][0], 2 * E[(r, A)][1]))
                H = 7 * H2 + 2 * C[(r, A)]
                if abs(G[0]) > BND or abs(G[1]) > BND or abs(H) > BND:
                    continue
                node = (G, H, A, d)
                if node not in seen:
                    seen.add(node)
                    dq.append(node)
    # states reaching a base in >=1 step (m>=1)
    pred = set()
    for G2, H2, A2, k in seen:
        for d in range(-20, 23):
            if (d - 85 * k) % 2:
                continue
            r = (d - 85 * k) // 2
            if not 0 <= r < 85:
                continue
            for rq in range(85):
                A = IMGS[A2][rq]
                G = add(mul(LAM, G2), (2 * E[(r, A)][0], 2 * E[(r, A)][1]))
                H = 7 * H2 + 2 * C[(r, A)]
                if abs(G[0]) > BND or abs(G[1]) > BND or abs(H) > BND:
                    continue
                pred.add((G, H, A, d))
    sols = []
    for s in range(1, len(L) + 1):
        for j in range(1, len(R) + 1):
            Tpsi = sub(psi(R[:j]), psi(L[-s:]))
            Tchi = chi(R[:j]) - chi(L[-s:])
            for A in "abcd":
                if (Tpsi, Tchi, A, j - s) in pred:
                    sols.append((s, j, Tpsi, Tchi, A))
    print(f"spanning: nodes={len(seen)} pred={len(pred)} sols={sols}")
    return sols

if __name__ == "__main__":
    finite_checks()
    assert left_crossing(L, IMGS) == []
    imgs_r = {a: IMGS[a][::-1] for a in "abcd"}
    assert left_crossing(R[::-1], imgs_r) == []
    assert spanning() == []
    print("ALL CHECKS PASSED")
