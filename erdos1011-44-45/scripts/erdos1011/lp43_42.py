#!/usr/bin/env python3
"""LP/Farkas representative bad-row certificates for n=42 (hence n=43).

For a residual case (s, ell, alpha cap, allowance, emax, exterior
restriction) and a bad row (R,J) (universe row value above the
coverage+parity threshold at emax for every grid price), the LP
encodes a counterexample: candidate edge variables x (all non-cycle
pairs, chords included), killed-support variables k_I for I in the
alpha-capped cycle universe, and, when slack t>=2 is used, cover
variables f_I for a rainbow cover family of size <= t-1.
Constraints: triangle-free, alpha cap, e<=emax, exterior
restriction, J independent, k_I = OR of edges inside I, price
failure for every grid price at slack t, and (t>=2) F independent,
covering complement and all critical colourings.
Here t=m+1 where m is the min rainbow cover size: a
counterexample with e+surplus>=allow+1 and slack>=m has row
value+2e>=2*allow+2t and a cover of size m<=t-1, so LP
infeasibility (possibly after branching) at t=m+1 closes that
m.  Non-full types need t=2..M (m>=M is closed by the universe
row-value bound); full types need t=1 (m=0), which is not
always infeasible.  Corrected 2026-12-20: the original
threshold 2*allow+2t+2 was one too weak for the bridge, and
certificates generated with it must be regenerated.
Representative rows are orbit representatives under dihedral x
exterior permutations; allowance is n=42, which implies n=43.
"""
import itertools
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_universe as g
import numpy as np
import pricing45 as p
from scipy.optimize import linprog


def w(m):
    return bin(m).count('1')


def cycle_edges(ell):
    return [(i, (i + 1) % ell) for i in range(ell)]


def univ(s, ell, alpha):
    E = cycle_edges(ell)
    return [m for m in range(1, 1 << s) if w(m) <= alpha
            and all(not (m >> i & 1 and m >> j & 1) for i, j in E)]


def perms(s, ell):
    out = []
    for flip in [False, True]:
        for shift in range(ell):
            cyc = [((-i + shift) % ell if flip else (i + shift) % ell)
                   for i in range(ell)]
            for ext in itertools.permutations(range(ell, s)):
                out.append(cyc + list(ext))
    return out


def apply_perm(mask, perm):
    r = 0
    for i, pv in enumerate(perm):
        if mask >> i & 1:
            r |= 1 << pv
    return r


def bad_types(s, ell, alpha, allow, emax):
    U = univ(s, ell, alpha)
    need = allow - emax
    bad = []
    for (rs, js), lst in g.row_data(s, U).items():
        thresh = 2 * need + 1 if rs == s else 2 * need + 3
        cand = p.candidate_prices(s, alpha).get((rs, js), [(4, 10)])
        prices = sorted(set((a + da, b + db) for a, b in cand
                            for da in range(-2, 3) for db in range(-4, 5)
                            if a + da >= 0 and b + db >= 0))
        vals = None
        for a, b in prices:
            v = g.vals_for(s, U, lst, a, b)
            vals = v if vals is None else np.minimum(vals, v)
        for (R, J), val in zip(lst, vals):
            if val > thresh:
                bad.append((R, J))
    P = perms(s, ell)
    reps = {}
    for R, J in bad:
        can = min((apply_perm(R, perm), apply_perm(J, perm)) for perm in P)
        reps.setdefault(can, (R, J))
    return U, bad, list(reps.values())


def colourings(s, ell):
    """Proper-on-cycle colourings up to colour permutation."""
    cyc = cycle_edges(ell)
    out = []
    for col in itertools.product(range(3), repeat=s):
        if any(col[i] == col[j] for i, j in cyc):
            continue
        can = min(tuple(perm[c] for c in col)
                  for perm in itertools.permutations(range(3)))
        if col == can:
            out.append(col)
    return out


def build_lp(s, ell, alpha, allow, emax, ext, R, J, t):
    cyc = cycle_edges(ell)
    cycset = set(cyc)
    cand = [(i, j) for i in range(s) for j in range(i + 1, s)
            if (i, j) not in cycset]
    cidx = {e: k for k, e in enumerate(cand)}
    U = univ(s, ell, alpha)
    O = R & ~J
    prices = [(a, b) for a in range(11) for b in range(21)]
    Is = U[:]
    Fs = [I for I in U if I & ~R] if t >= 2 else []
    n = len(cand) + len(Is) + len(Fs)
    kidx = {I: len(cand) + i for i, I in enumerate(Is)}
    fidx = {I: len(cand) + len(Is) + i for i, I in enumerate(Fs)}
    rows, rhs = [], []

    def add(coefs, ub):
        row = np.zeros(n)
        for idx, c in coefs:
            row[idx] += c
        rows.append(row)
        rhs.append(ub)

    for a, b, c in itertools.combinations(range(s), 3):
        pairs = [(a, b), (a, c), (b, c)]
        add([(cidx[e], 1) for e in pairs if e in cidx],
            2 - sum(1 for e in pairs if e in cycset))
    for S in itertools.combinations(range(s), alpha + 1):
        if any(i in S and j in S for i, j in cyc):
            continue
        add([(cidx[e], -1) for e in cand if e[0] in S and e[1] in S], -1)
    add([(i, 1) for i in range(len(cand))], emax - ell)
    if ext == 'edgeless':
        for e in cand:
            if e[0] >= ell:
                add([(cidx[e], 1)], 0)
    elif ext == 'star':
        extpairs = [e for e in cand if e[0] >= ell]
        for e, f in itertools.combinations(extpairs, 2):
            if len({e[0], e[1], f[0], f[1]}) == 4:
                add([(cidx[e], 1), (cidx[f], 1)], 1)
    for I in Is:
        opts = [cidx[e] for e in cand if I >> e[0] & 1 and I >> e[1] & 1]
        add([(kidx[I], 1)] + [(x, -1) for x in opts], 0)
        for x in opts:
            add([(x, 1), (kidx[I], -1)], 0)
    # row failure at t=m+1 (m=min rainbow cover):
    # value + 2e >= 2*allow + 2t  (corrected 2026-12-20;
    # the old +2 threshold was one too weak for the bridge)
    RHS = 2 * allow + 2 * t
    for a, b in prices:
        base = w(J) * (b + a * w(O))
        total, coefs = 0, []
        for I in Is:
            if not I & R:
                continue
            ex = max(0, 2 * w(I) - a * w(I & O)
                     - b * (1 if I & J else 0))
            if ex:
                coefs.append((kidx[I], ex))
                total += ex
        add(coefs + [(i, -2) for i in range(len(cand))],
            base + total + 2 * ell - RHS)
    # closing cycle edge variable is 0 in the valuation
    if (0, ell - 1) in cidx:
        add([(cidx[(0, ell - 1)], 1)], 0)
    # rainbow independent set exists for every proper colouring
    for col in colourings(s, ell):
        rainbow = [I for I in U
                   if len({col[v] for v in range(s)
                           if I >> v & 1}) == 3]
        if not rainbow:
            continue
        coefs = [(cidx[e], -1) for e in cand
                 if col[e[0]] == col[e[1]]]
        coefs += [(kidx[I], 1) for I in rainbow]
        add(coefs, len(rainbow) - 1)
    if t >= 2:
        add([(fidx[I], 1) for I in Fs], t - 1)
        for I in Fs:
            add([(fidx[I], 1), (kidx[I], 1)], 1)
        for v in range(s):
            if not R >> v & 1:
                add([(fidx[I], -1) for I in Fs if I >> v & 1], -1)
        for col in colourings(s, ell):
            rainbow = [I for I in U
                       if len({col[v] for v in range(s)
                               if I >> v & 1}) == 3]
            if not rainbow:
                continue
            sub = [I for I in rainbow if not I & ~R]
            coefs = [(fidx[I], -1) for I in rainbow if I in fidx]
            coefs += [(cidx[e], -1) for e in cand
                      if col[e[0]] == col[e[1]]]
            coefs += [(kidx[I], 1) for I in sub]
            add(coefs, len(sub) - 1)
    bounds = [(0, 1)] * n
    for e in cand:
        if J >> e[0] & 1 and J >> e[1] & 1:
            bounds[cidx[e]] = (0, 0)
    return cand, Is, Fs, np.array(rows), np.array(rhs, float), bounds


def lp_branch(s, ell, alpha, allow, emax, ext, R, J, t,
              max_nodes=4000):
    cand, Is, Fs, A, rhs, bounds0 = build_lp(
        s, ell, alpha, allow, emax, ext, R, J, t)
    n = A.shape[1]
    nodes = leaves = maxdepth = 0
    sys.setrecursionlimit(10000)

    def branch(bounds, depth):
        nonlocal nodes, leaves, maxdepth
        nodes += 1
        maxdepth = max(maxdepth, depth)
        if nodes > max_nodes:
            return False
        res = linprog(c=np.zeros(n), A_ub=A, b_ub=rhs,
                      bounds=bounds, method='highs')
        if not res.success:
            leaves += 1
            return True
        x = res.x
        frac = [(abs(x[i] - .5), i) for i in range(n)
                if 1e-6 < x[i] < 1 - 1e-6]
        if not frac:
            return False
        fracx = [u for u in frac if u[1] < len(cand)]
        i = min(fracx or frac)[1]
        for val in [0, 1]:
            b2 = list(bounds)
            b2[i] = (val, val)
            if not branch(b2, depth + 1):
                return False
        return True

    ok = branch(bounds0, 0)
    return ok, nodes, leaves, maxdepth, n, len(A)


def type_ts(s, ell, alpha, allow, emax, R, J):
    """t values needing certificates for a bad-row type.
    t=m+1 where m=min rainbow cover.  Non-full: m>=1, and
    m>=M is closed by the universe row-value bound
    valU <= 2*need+2*M+1, so t=2..M.  Full: m>=0, t=1
    (no cover rows; may be infeasible only with rainbow rows,
    otherwise the m=0 case is open)."""
    import math
    U = univ(s, ell, alpha)
    best = min(g.vals_for(s, U, [(R, J)], a, b)[0]
               for a in range(11) for b in range(21))
    need = allow - emax
    M = math.ceil((best - 2 * need - 1) / 2)
    if R == (1 << s) - 1:
        return [1], int(best), M
    return list(range(2, M + 1)), int(best), M


CASES = [
    ("s8l5", 8, 5, 5, 40, 13, None),
    ("s8l7", 8, 7, 4, 40, 13, None),
    ("s9a4l5", 9, 5, 4, 57, 17, None),
    ("s9a4l7", 9, 7, 4, 57, 17, None),
    ("s9a4l9", 9, 9, 4, 57, 17, None),
    ("s9a5l5", 9, 5, 5, 57, 16, None),
    ("s9a5l7", 9, 7, 5, 57, 16, None),
    ("s9a6l5edge", 9, 5, 6, 57, 13, 'edgeless'),
    ("s10a4l5", 10, 5, 4, 73, 21, None),
    ("s10a4l7", 10, 7, 4, 73, 21, None),
    ("s10a4l9", 10, 9, 4, 73, 21, None),
    ("s10a5l5", 10, 5, 5, 73, 21, None),
    ("s10a5l7", 10, 7, 5, 73, 21, None),
    ("s10a5l9", 10, 9, 5, 73, 21, None),
    ("s10a6l5star", 10, 5, 6, 73, 19, 'star'),
    ("s10a6l7edge", 10, 7, 6, 73, 19, 'edgeless'),
    ("s10a7l5edge", 10, 5, 7, 73, 15, 'edgeless'),
]

if __name__ == '__main__':
    wanted = sys.argv[1:]
    for name, s, ell, alpha, allow, emax, ext in CASES:
        if wanted and name not in wanted:
            continue
        t0 = time.time()
        U, bad, reps = bad_types(s, ell, alpha, allow, emax)
        print(f"{name}: |U|{len(U)} bad{len(bad)} types{len(reps)} "
              f"t{time.time()-t0:.1f}", flush=True)
        for R, J in reps:
            for t in type_ts(s, ell, alpha, allow, emax, R, J)[0]:
                t0 = time.time()
                ok, nodes, leaves, depth, n, nrows = lp_branch(
                    s, ell, alpha, allow, emax, ext, R, J, t)
                print(f"  R{R} J{J} sizes{w(R)},{w(J)} t{t} ok{ok} "
                      f"nodes{nodes} leaves{leaves} depth{depth} "
                      f"vars{n} rows{nrows} t{time.time()-t0:.1f}",
                      flush=True)
                pass


def build_rows_code(s, ell, alpha, allow, emax, ext, R, J, t):
    """Rows in Lean erdos1011LPRows order, variable codes as in Lean.
    Returns (rows, ub) with rows = [(coeffs, lo, hi)]."""
    cyc = cycle_edges(ell)
    cycset = set(cyc)
    cand = [(i, j) for i in range(s) for j in range(i + 1, s)
            if (i, j) not in cycset]
    code = lambda e: 10 * e[0] + e[1]
    U = univ(s, ell, alpha)
    Fs = [I for I in U if I & ~R] if t >= 2 else []
    O = R & ~J
    rows = []
    for a, b, c in itertools.combinations(range(s), 3):
        pairs = [(a, b), (a, c), (b, c)]
        coeffs = [(code(e), 1) for e in pairs if e not in cycset]
        rows.append((coeffs, None,
                     2 - sum(1 for e in pairs if e in cycset)))
    for S in range(1 << s):
        if w(S) != alpha + 1:
            continue
        if any(S >> i & 1 and S >> ((i + 1) % ell) & 1
               for i in range(ell)):
            continue
        rows.append(([(code(e), -1) for e in cand
                       if S >> e[0] & 1 and S >> e[1] & 1],
                     None, -1))
    rows.append(([(code(e), 1) for e in cand], None, emax - ell))
    if ext == 'edgeless':
        for e in cand:
            if e[0] >= ell:
                rows.append(([(code(e), 1)], None, 0))
    elif ext == 'star':
        extpairs = [e for e in cand if e[0] >= ell]
        for e in extpairs:
            for f in extpairs:
                if (e[0] < f[0] and len({e[0], e[1], f[0], f[1]}) == 4):
                    rows.append(([(code(e), 1), (code(f), 1)],
                                 None, 1))
    for I in U:
        opts = [e for e in cand if I >> e[0] & 1 and I >> e[1] & 1]
        rows.append(([(100 + I, 1)] + [(code(e), -1) for e in opts],
                     None, 0))
        for e in opts:
            rows.append(([(code(e), 1), (100 + I, -1)], None, 0))
    RHS = 2 * allow + 2 * t
    for a in range(11):
        for b in range(21):
            base = w(J) * (b + a * w(O))
            total, coeffs = 0, []
            for I in U:
                if not I & R:
                    continue
                ex = max(0, 2 * w(I) - a * w(I & O)
                         - b * (1 if I & J else 0))
                total += ex
                if ex:
                    coeffs.append((100 + I, ex))
            coeffs += [(code(e), -2) for e in cand]
            rows.append((coeffs, None,
                         base + total + 2 * ell - RHS))
    for e in cand:
        if J >> e[0] & 1 and J >> e[1] & 1:
            rows.append(([(code(e), 1)], None, 0))
    rows.append(([(ell - 1, 1)], None, 0))
    for col in colourings(s, ell):
        rainbow = [I for I in U
                   if len({col[v] for v in range(s)
                           if I >> v & 1}) == 3]
        if not rainbow:
            continue
        coeffs = [(code(e), -1) for e in cand
                  if col[e[0]] == col[e[1]]]
        coeffs += [(100 + I, 1) for I in rainbow]
        rows.append((coeffs, None, len(rainbow) - 1))
    if t >= 2:
        rows.append(([(1124 + I, 1) for I in Fs], None, t - 1))
        for I in Fs:
            rows.append(([(1124 + I, 1), (100 + I, 1)], None, 1))
        for v in range(s):
            if not R >> v & 1:
                rows.append(([(1124 + I, -1) for I in Fs
                               if I >> v & 1], None, -1))
        for col in colourings(s, ell):
            rainbow = [I for I in U
                       if len({col[v] for v in range(s)
                               if I >> v & 1}) == 3]
            if not rainbow:
                continue
            sub = [I for I in rainbow if not I & ~R]
            coeffs = [(1124 + I, -1) for I in rainbow if I & ~R]
            coeffs += [(code(e), -1) for e in cand
                       if col[e[0]] == col[e[1]]]
            coeffs += [(100 + I, 1) for I in sub]
            rows.append((coeffs, None, len(sub) - 1))
    return rows, [1] * 2148


def farkas_leaves_code(s, ell, alpha, allow, emax, ext, R, J, t,
                       seed=0):
    """Branch-tree Farkas leaves for one representative bad row.
    Raises RuntimeError if an integral counterexample exists."""
    import farkas40 as f40
    rows, _ub = build_rows_code(s, ell, alpha, allow, emax, ext,
                                R, J, t)
    codes = sorted({j for coeffs, _lo, _hi in rows
                    for j, _c in coeffs})
    comp = {code: i for i, code in enumerate(codes)}
    rows_c = [([(comp[j], c) for j, c in coeffs], lo, hi)
              for coeffs, lo, hi in rows]
    leaves = f40.farkas_leaves(rows_c, [1] * len(codes), seed=seed)
    for leaf in leaves:
        leaf["path"] = [[codes[j], lo, hi]
                        for j, lo, hi in leaf["path"]]
        leaf["bcert"] = [[codes[j], side, mult]
                         for j, side, mult in leaf["bcert"]]
    return leaves


def _lean_cert(xs):
    return "[" + ", ".join(
        f"({i}, {str(side).lower()}, {m})"
        for i, side, m in sorted(xs)) + "]"


def _lean_branch(path):
    def fmt(r):
        j, lo, hi = r
        los = "none" if lo is None else f"some ({lo} : Int)"
        his = "none" if hi is None else f"some ({hi} : Int)"
        return f"⟨[({j}, (1 : Int))], {los}, {his}⟩"
    return "[" + ", ".join(fmt(r) for r in path) + "]"


def emit_case_lean(case, out_path):
    """Emit Farkas leaf theorems for all bad-row types of a case.
    Returns (types, leaves)."""
    name, s, ell, alpha, allow, emax, ext = case
    ext_code = {None: 0, 'edgeless': 1, 'star': 2}[ext]
    U, bad, reps = bad_types(s, ell, alpha, allow, emax)
    lines = ["import ProofLab.Erdos1011PricingLP", "",
             f"/- LP/Farkas 잎 인증서: {name} (s={s}, ℓ={ell}, "
             f"α≤{alpha}, allowance={allow}, emax={emax}, "
             f"ext={ext}). 나쁜 행 {len(bad)}개, 대표형 {len(reps)}개. "
             f"생성: scripts/erdos1011/lp43_42.py -/", ""]
    total_leaves = 0
    for R, J in reps:
        full = R == (1 << s) - 1
        done = False
        for t in ([0, 1, 2, 3] if full else [1, 2, 3]):
            try:
                leaves = farkas_leaves_code(
                    s, ell, alpha, allow, emax, ext, R, J, t,
                    seed=R * 1000 + J)
            except RuntimeError:
                continue
            done = True
            break
        assert done, (name, R, J)
        total_leaves += len(leaves)
        for li, leaf in enumerate(leaves):
            branch = _lean_branch(leaf["path"])
            rows_expr = (f"erdos1011LPRows {s} {ell} {alpha} {allow} "
                         f"{emax} {ext_code} {R} {J} {t}")
            lines += [
                "set_option maxRecDepth 65536 in",
                f"theorem erdos1011_lp_{name}_R{R}J{J}t{t}_leaf{li} "
                f"(x : Nat → Int)",
                f"    (hrows : ∀ r ∈ {rows_expr} ++ {branch},",
                "      r.Satisfies x)",
                "    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)",
                f"    (hidx : ∀ r ∈ {rows_expr} ++ {branch},",
                "      ∀ p ∈ r.coeffs, p.1 < 4096) :",
                "    False :=",
                f"  erdos1011_lp_leaf_infeasible {branch}",
                f"    {_lean_cert(leaf['cert'])}",
                f"    {_lean_cert(leaf['bcert'])} (by decide +kernel) x",
                "    hrows hbounds hidx",
                ""]
        print(f"{name} R{R} J{J} t{t} leaves{len(leaves)}",
              flush=True)
    with open(out_path, 'w') as f:
        f.write("\n".join(lines))
    return len(reps), total_leaves


def _lean_rows(rows):
    def fmt(r):
        coeffs, lo, hi = r
        cs = "[" + ", ".join(f"({j}, ({c} : Int))"
                             for j, c in coeffs) + "]"
        los = "none" if lo is None else f"some ({lo} : Int)"
        his = "none" if hi is None else f"some ({hi} : Int)"
        return f"⟨{cs}, {los}, {his}⟩"
    return "[" + ",\n    ".join(fmt(r) for r in rows) + "]"



def emit_case_lean_v2(case, out_path):
    """Like emit_case_lean, but rows are literal per bad-row type
    (shared by leaves) with one decide equality to erdos1011LPRows."""
    name, s, ell, alpha, allow, emax, ext = case
    ext_code = {None: 0, 'edgeless': 1, 'star': 2}[ext]
    U, bad, reps = bad_types(s, ell, alpha, allow, emax)
    lines = ["import ProofLab.Erdos1011PricingLPLeaf", "",
             f"/- LP/Farkas 잎 인증서: {name} (s={s}, ℓ={ell}, "
             f"α≤{alpha}, allowance={allow}, emax={emax}, "
             f"ext={ext}). 나쁜 행 {len(bad)}개, 대표형 {len(reps)}개. "
             f"생성: scripts/erdos1011/lp43_42.py -/", ""]
    total_leaves = 0
    for R, J in reps:
     for t in type_ts(s, ell, alpha, allow, emax, R, J)[0]:
        leaves = farkas_leaves_code(
            s, ell, alpha, allow, emax, ext, R, J, t,
            seed=R * 1000 + J + t)
        total_leaves += len(leaves)
        rows, _ub = build_rows_code(s, ell, alpha, allow, emax,
                                    ext, R, J, t)
        rows_name = f"erdos1011LP_{name}_R{R}J{J}t{t}_rows"
        rows_expr = (f"erdos1011LPRows {s} {ell} {alpha} {allow} "
                     f"{emax} {ext_code} {R} {J} {t}")
        lines += ["set_option maxRecDepth 65536 in",
                  f"def {rows_name} : List Erdos1011Row :=",
                  "  " + _lean_rows(rows), "",
                  "set_option maxRecDepth 65536 in",
                  f"theorem {rows_name}_eq :",
                  f"    {rows_name} = {rows_expr} := by",
                  "  decide +kernel", ""]
        for li, leaf in enumerate(leaves):
            branch = _lean_branch(leaf["path"])
            lines += [
                "set_option maxRecDepth 65536 in",
                f"theorem erdos1011_lp_{name}_R{R}J{J}t{t}_leaf{li} "
                f"(x : Nat → Int)",
                f"    (hrows : ∀ r ∈ {rows_expr} ++ {branch},",
                "      r.Satisfies x)",
                "    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)",
                f"    (hidx : ∀ r ∈ {rows_expr} ++ {branch},",
                "      ∀ p ∈ r.coeffs, p.1 < 4096) :",
                "    False := by",
                f"  rw [← {rows_name}_eq] at hrows hidx",
                f"  exact erdos1011_lp_leaf_infeasible_rows {rows_name} {branch}",
                f"    {_lean_cert(leaf['cert'])}",
                f"    {_lean_cert(leaf['bcert'])} (by decide +kernel) x",
                "    hrows hbounds hidx",
                ""]
        print(f"{name} R{R} J{J} t{t} leaves{len(leaves)}",
              flush=True)
    with open(out_path, 'w') as f:
        f.write("\n".join(lines))
    return len(reps), total_leaves
