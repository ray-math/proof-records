#!/usr/bin/env python3
"""SAT encoding for n=43/42 model pricing cases (Erdos #1011).

For a residual case (s, ell, alpha, E, need): K triangle-free on Fin s,
containing the labelled ell-cycle, alpha(K) <= alpha, e(K) = E.
Claim: surplus <= need via coverage+parity pricing over the universe
U = independent sets of the cycle with size <= alpha, using a short
price list per bad row size.  The CNF encodes a counterexample:
edge variables for candidate pairs, triangle/alpha/cardinality
clauses, and a bad-row selector b_r forcing J independent and, for
every price in the list, removed contributor sum < excess.
UNSAT (cadical LRAT) therefore certifies the pricing clearance.
"""
import itertools, os, sys, time
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pricing45 as p


def row_value(U, Rr, J, a, b):
    O = Rr & ~J
    v = p.w(J) * (b + a * p.w(O))
    for I in U:
        if I & Rr:
            v += max(0, 2 * p.w(I) - a * p.w(I & O) - b * (1 if I & J else 0))
    return v


def price_list(Ua, r, j, K):
    Rr, J = (1 << r) - 1, (1 << j) - 1
    vals = sorted((row_value(Ua, Rr, J, a, b), a, b)
                  for a in range(10) for b in range(20))
    return [(a, b) for _, a, b in vals[:K]]


def minimal_subsets(contrib, excess):
    """Subsets of indices with contrib sum >= excess, minimal."""
    out = []
    n = len(contrib)
    # recursion with pruning; contrib sorted descending for speed
    order = sorted(range(n), key=lambda i: -contrib[i][1])
    vals = [contrib[i][1] for i in order]
    suffix = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suffix[i] = suffix[i + 1] + vals[i]

    def rec(i, chosen, total):
        if total >= excess:
            # minimal if removing any element drops below excess
            if all(total - contrib[c][1] < excess for c in chosen):
                out.append(tuple(chosen))
            return
        if i == n or total + suffix[i] < excess:
            return
        chosen.append(order[i]); rec(i + 1, chosen, total + vals[i]); chosen.pop()
        rec(i + 1, chosen, total)
    rec(0, [], 0)
    return out


def gen(s, ell, alpha, E, need, Kprices=4):
    t0 = time.time()
    cyc = [(i, (i + 1) % ell) for i in range(ell)]
    cand = [(i, j) for i in range(s) for j in range(i + 1, s)
            if (i, j) not in cyc and not (i < ell and j < ell)]
    cidx = {e: k + 1 for k, e in enumerate(cand)}
    clauses = []  # (tag, lits)
    for a, b, c in itertools.combinations(range(s), 3):
        pairs = [(a, b), (a, c), (b, c)]
        if any(x < ell and y < ell and (x, y) not in cyc for x, y in pairs):
            continue
        lits = [-cidx[e] for e in pairs if e in cidx]
        if lits:
            clauses.append((("tri", a, b, c), lits))
    for S in itertools.combinations(range(s), alpha + 1):
        if any(i in S and j in S for i, j in cyc):
            continue
        clauses.append((("alpha", S),
                        [cidx[e] for e in cand if e[0] in S and e[1] in S]))
    nvar = len(cand)
    extra = E - ell
    xs = list(range(1, len(cand) + 1))

    def at_most(lits, k, tag):
        nonlocal nvar
        if k >= len(lits):
            return
        sv = {}
        for i in range(len(lits) - 1):
            for j in range(k):
                nvar += 1; sv[i, j] = nvar
        for i, y in enumerate(lits):
            if i == 0:
                clauses.append(((tag, i, 0), [-y, sv[0, 0]]))
                for j in range(1, k):
                    clauses.append(((tag, i, j), [-sv[0, j]]))
            elif i == len(lits) - 1:
                clauses.append(((tag, i, k), [-y, -sv[i - 1, k - 1]]))
            else:
                clauses.append(((tag, i, 0), [-y, sv[i, 0]]))
                clauses.append(((tag, i, -1), [-sv[i - 1, 0], sv[i, 0]]))
                for j in range(1, k):
                    clauses.append(((tag, i, j),
                                    [-y, -sv[i - 1, j - 1], sv[i, j]]))
                    clauses.append(((tag, i, -1 - j),
                                    [-sv[i - 1, j], sv[i, j]]))
                clauses.append(((tag, i, k), [-y, -sv[i - 1, k - 1]]))
    at_most(xs, extra, "cardle")
    at_most([-x for x in xs], len(xs) - extra, "cardge")

    Ua = [m for m in range(1, 1 << s) if p.w(m) <= alpha]
    bad_sizes = []
    for r in range(s + 1):
        for j in range(1, min(r, alpha) + 1):
            thresh = 2 * need + 1 if r == s else 2 * need + 3
            prices = price_list(Ua, r, j, Kprices)
            if all(row_value(Ua, (1 << r) - 1, (1 << j) - 1, a, b) > thresh
                   for a, b in prices):
                bad_sizes.append((r, j, prices))
    U = [m for m in p.indep(s, cyc) if p.w(m) <= alpha]
    bad = []
    for r, j, prices in bad_sizes:
        thresh = 2 * need + 1 if r == s else 2 * need + 3
        for J in U:
            if p.w(J) != j:
                continue
            rest = [v for v in range(s) if not J >> v & 1]
            for ex in itertools.combinations(rest, r - j):
                Rr = J
                for v in ex:
                    Rr |= 1 << v
                vals = [(row_value(U, Rr, J, a, b), a, b) for a, b in prices]
                if all(v > thresh for v, _, _ in vals):
                    bad.append((Rr, J, thresh, vals))
    print(f"s{s} ell{ell} a{alpha} E{E} need{need}: bad_sizes="
          f"{[(r,j) for r,j,_ in bad_sizes]} badrows={len(bad)} "
          f"clauses_before={len(clauses)} vars={nvar} t={time.time()-t0:.1f}",
          flush=True)
    kvar = {}

    def get_k(I):
        nonlocal nvar
        if I not in kvar:
            nvar += 1; kvar[I] = nvar
            opts = [cidx[e] for e in cand if I >> e[0] & 1 and I >> e[1] & 1]
            clauses.append((("kdef", I), [-nvar] + opts))
            for x in opts:
                clauses.append((("kuse", I, x), [-x, nvar]))
        return kvar[I]

    bvars = []
    for ri, (Rr, J, thresh, prices) in enumerate(bad):
        nvar += 1; bv = nvar; bvars.append(bv)
        for e in cand:
            if J >> e[0] & 1 and J >> e[1] & 1:
                clauses.append((("jindep", ri, e), [-bv, -cidx[e]]))
        O = Rr & ~J
        for v, a, b in prices:
            excess = v - thresh
            contrib = []
            for I in U:
                if not I & Rr:
                    continue
                exv = max(0, 2 * p.w(I) - a * p.w(I & O)
                          - b * (1 if I & J else 0))
                if exv:
                    contrib.append((I, exv))
            if excess == 1:
                Q = set()
                for I, _ in contrib:
                    for e in cand:
                        if I >> e[0] & 1 and I >> e[1] & 1:
                            Q.add(cidx[e])
                for x in sorted(Q):
                    clauses.append((("hit", ri, a, b, x), [-bv, -x]))
            else:
                for sub in minimal_subsets(contrib, excess):
                    clauses.append((("sum", ri, a, b,
                                     tuple(contrib[i][0] for i in sub)),
                                    [-bv] + [-get_k(contrib[i][0])
                                             for i in sub]))
    clauses.append((("badchoice",), bvars))
    print(f"  total clauses={len(clauses)} vars={nvar} kvars={len(kvar)} "
          f"t={time.time()-t0:.1f}", flush=True)
    return nvar, clauses, bad


if __name__ == '__main__':
    s, ell, alpha, E, need, K = [int(x) for x in sys.argv[1:7]]
    nvar, clauses, bad = gen(s, ell, alpha, E, need, K)
    with open(sys.argv[7], 'w') as f:
        f.write(f"p cnf {nvar} {len(clauses)}\n")
        for _, c in clauses:
            f.write(' '.join(map(str, c)) + ' 0\n')
