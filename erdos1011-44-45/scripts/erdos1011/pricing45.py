#!/usr/bin/env python3
"""n=45 joint certificates for Erdos #1011 residual cases s=8,9,10.

Conclusion checked by this script: e(R) + surplus <= allowance(45,s)
for s=8 (43), s=9 (61), s=10 (79).  Together with the Agrawal/Kitamura
reduction (s<=6 and s>=12 excluded for every n, s=7 bound 21 <= 24,
s=11 degree-average excluded at n=45 since 45*34=1530 < 4*386) this
gives M_5(45) <= floor(39^2/4)+5 = 385 at the level of a computation
certificate.  Lean formalisation is NOT done here.

Method.  Pricing lemma (Agrawal UniformPacking.supportSurplus_le_of_values):
if A,B subseteq U are DegreeCompatible and for every mask Rr and J in U
with J subseteq Rr there are prices a,b >= 0 with
  value(U,Rr,J,a,b) = |J|(b + a|Rr\\J|)
      + sum_{I in U, I meets Rr} max(0, 2|I| - a|I cap (Rr\\J)| - b[I meets J])
      < 2(q+1),
then surplus(A,B) <= q.  pricing46.py used the fixed price tables of the
n>=47 proof, filtered by the actual residual R.  The gain here is to
optimise the (integer) prices row by row for U = independent sets of the
actual R: on the tight branches this drops the bound by 2-6, more than
the 1-2 shortfall at n=45.  Family-size caps and the rainbow condition
turn out not to be needed: adding a cap price lambda to the pricing dual
does not improve the alpha-class worst rows (lambda=0 is optimal, checked
in cap_check below), and no rainbow constraint is used anywhere.

Coverage.  R is triangle-free and non-bipartite, so it contains an odd
cycle of length ell in {5,7} (s=8) or {5,7,9} (s=9,10), and
alpha(R) <= s-(ell+1)/2.  Generic pricing bounds q(alpha) over all
supports of size <= alpha (s=9,10) resp. over cycleTypes (s=8) are
verified in generic_checks.  Edge maxima: ell=5 by the pentagon bound
e <= 5+2(s-5)+(s-5)^2/4 (13/17/21 for s=8/9/10, Agrawal
edges_of_pentagon); ell=7,9 by the no-model enumerations below.
Hence e(R) <= 13/17/21 for s=8/9/10.  The remaining tight subcases,
where e + q(alpha) exceeds the allowance, are enumerated up to the
dihedral x exterior-permutation group and priced model by model:

  s=8 (allow 43): ell=7, e<=11: 11+q31=42.  ell=5, e<=9: 9+q34=43.
    Priced: ell=5 e=10..13, ell=7 e=12..13.
  s=9 (allow 61): alpha<=4: 17+q43=60.  alpha=5: e<=14 gives 61;
    e=17 excluded by enumeration (ell=5,7; alpha=5 impossible for
    ell=9); priced e=15,16 for ell=5,7.  alpha=6 (only ell=5, exterior
    edgeless since a 6-independent set contains all 4 exterior vertices):
    e<=10 gives 61; priced e=11,12,13 (e<=13 as exterior edgeless).
  s=10 (allow 79): alpha<=4: 21+q55=76.  alpha=5: e<=20 gives 79;
    priced e=21 for ell=5,7,9.  alpha=6: e<=16 gives 79; e=20,21
    excluded by enumeration; priced e=17,18,19 for ell=5 (exterior
    graph is a star: alpha=6 forces an exterior independent 4-set, so
    exterior edges pairwise intersect, and triangle-free gives a star)
    and ell=7 (exterior edgeless: a 6-independent set contains all 3
    exterior vertices).  alpha=7 (only ell=5, exterior edgeless):
    e<=13 gives 79; priced e=14,15 (e<=15 as exterior edgeless).

Enumeration: labelled cycle on vertices 0..ell-1, exterior vertices
ell..s-1; all chord sets, exterior-to-cycle neighbourhoods (independent
in the cycle, avoiding chord endpoints), and triangle-free exterior
graphs are generated, filtered by edge count and alpha, and reduced to
orbit representatives.  Pricing is isomorphism-invariant, so checking
representatives suffices.  Prices are searched over an integer grid;
candidate prices near the alpha-class optimum are tried first for speed,
with an exact grid search as fallback for any row they fail to certify.

Runtime ~2 minutes on 4 cores (python3 pricing45.py [--jobs N]).
"""
import argparse
import itertools
import sys
import time
from collections import Counter, defaultdict
from multiprocessing import Pool

import numpy as np


def w(m):
    return bin(m).count("1")


def indep(s, E):
    return [m for m in range(1, 1 << s)
            if all(not (m >> i & 1 and m >> j & 1) for i, j in E)]


# ---------------------------------------------------------------- pricing
GRID = [(a, b) for a in range(17) for b in range(29)]
GA = np.array([a for a, b in GRID])
GB = np.array([b for a, b in GRID])
POPCOUNT = np.array([bin(i).count("1") for i in range(1024)], dtype=np.int64)


def row_min_int(U, Rr, J):
    """Min of value(U,Rr,J,a,b) over the integer price grid."""
    outside = Rr & ~J
    co, cj = w(outside), w(J)
    cls = {}
    for I in U:
        if not I & Rr:
            continue
        key = (w(I & outside), 1 if I & J else 0, 2 * w(I))
        cls[key] = cls.get(key, 0) + 1
    if not cls:
        return 0, (0, 0)
    u = np.array([k[0] for k in cls])
    v = np.array([k[1] for k in cls])
    t = np.array([k[2] for k in cls])
    n = np.array(list(cls.values()))
    excess = np.maximum(0, t[None, :] - GA[:, None] * u[None, :]
                        - GB[:, None] * v[None, :])
    vals = cj * (GB + GA * co) + excess @ n
    k = int(np.argmin(vals))
    return int(vals[k]), GRID[k]


_cand_cache = {}


def candidate_prices(s, alpha):
    """Price pairs near the alpha-class optimum, per (row size, |J|)."""
    if (s, alpha) in _cand_cache:
        return _cand_cache[(s, alpha)]
    U = [m for m in range(1, 1 << s) if w(m) <= alpha]
    cand = {}
    for r in range(s + 1):
        for j in range(1, min(r, alpha) + 1):
            _, (a, b) = row_min_int(U, (1 << r) - 1, (1 << j) - 1)
            cand[(r, j)] = [(aa, bb) for aa in range(max(0, a - 1), a + 2)
                            for bb in range(max(0, b - 1), b + 2)]
    _cand_cache[(s, alpha)] = cand
    return cand


def pricing_bound_fast(s, E, need):
    """Certify surplus <= need for residual edge list E.

    Returns (ok, worst_value, worst_row); worst_value is the largest
    certified row value, so surplus <= worst_value // 2.
    """
    U = indep(s, E)
    alpha = max(w(m) for m in U)
    cand = candidate_prices(s, alpha)
    Uarr = np.array(U, dtype=np.int64)
    sizes = np.array([w(m) for m in U], dtype=np.int64)
    thresh = 2 * need + 1
    worst, worstrow = 0, None
    for J in U:
        j = w(J)
        rest = [v for v in range(s) if not J >> v & 1]
        omasks = []
        for k in range(len(rest) + 1):
            for extra in itertools.combinations(rest, k):
                o = 0
                for v in extra:
                    o |= 1 << v
                omasks.append(o)
        Oarr = np.array(omasks, dtype=np.int64)
        osizes = POPCOUNT[Oarr]
        u = POPCOUNT[Oarr[:, None] & Uarr[None, :]]  # |I cap O|
        v = (Uarr & J) != 0
        for osize in range(len(rest) + 1):
            idx = np.where(osizes == osize)[0]
            if len(idx) == 0:
                continue
            pairs = cand.get((j + osize, j), [(0, 0)])
            ug = u[idx]
            best, bestab = None, None
            for (a, b) in pairs:
                excess = np.maximum(0, (2 * sizes - b * v)[None, :] - a * ug)
                excess[(ug == 0) & (~v)[None, :]] = 0
                vals = j * (b + a * osize) + excess.sum(axis=1)
                if best is None:
                    best, bestab = vals, [(a, b)] * len(idx)
                else:
                    upd = vals < best
                    best = np.where(upd, vals, best)
                    for t in np.where(upd)[0]:
                        bestab[t] = (a, b)
            for t, oi in enumerate(idx):
                val, ab = int(best[t]), bestab[t]
                Rr = J | int(Oarr[oi])
                if val > thresh:  # exact fallback for this row
                    val, ab = row_min_int(U, Rr, J)
                    if val > thresh:
                        return False, val, (Rr, J, ab)
                if val > worst:
                    worst, worstrow = val, (Rr, J, ab)
    return True, worst, worstrow


# ------------------------------------------------------------- enumeration
def cycle_assign_opts(ell):
    return [m for m in range(1 << ell)
            if not any(m >> i & 1 and m >> (i + 1) % ell & 1
                       for i in range(ell))]


def chord_list(ell):
    return [(i, j) for i in range(ell) for j in range(i + 1, ell)
            if min(j - i, ell - (j - i)) >= 3]


def chords_ok(ell, chords):
    E = set(tuple(sorted(e)) for e in
            [(i, (i + 1) % ell) for i in range(ell)] + list(chords))
    return not any((a, b) in E and (a, c) in E and (b, c) in E
                   for a, b, c in itertools.combinations(range(ell), 3))


def ext_graphs(k, star=False):
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    out = defaultdict(list)
    for mask in range(1 << len(pairs)):
        ee = [pairs[t] for t in range(len(pairs)) if mask >> t & 1]
        if any(all(p in ee for p in [(a, b), (a, c), (b, c)])
               for a, b, c in itertools.combinations(range(k), 3)):
            continue
        if star and ee and not any(all(c in e for e in ee)
                                   for c in range(k)):
            continue
        out[len(ee)].append(ee)
    return out


def alpha_exact(s, E, target):
    """target: int (exact alpha), (lo,hi), or None."""
    if target is None:
        return True
    adj = [0] * s
    for i, j in E:
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def exists_indep(k):
        def rec(cands, chosen):
            if chosen == k:
                return True
            while cands:
                if chosen + w(cands) < k:
                    return False
                v = (cands & -cands).bit_length() - 1
                if rec(cands & ~((1 << v) | adj[v]), chosen + 1):
                    return True
                cands &= ~(1 << v)
            return False
        return rec((1 << s) - 1, 0)

    if isinstance(target, tuple):
        lo, hi = target
        return (lo == 0 or exists_indep(lo)) and not exists_indep(hi + 1)
    return exists_indep(target) and not exists_indep(target + 1)


def gen_models(s, ell, e_targets, alpha_target,
               ext_edgeless=False, ext_star=False):
    """Yield (e, edge list) for triangle-free R containing the labelled
    ell-cycle on vertices 0..ell-1, with e in e_targets and alpha as given."""
    k = s - ell
    opts = cycle_assign_opts(ell)
    assign_by_total = defaultdict(list)
    for tup in itertools.product(opts, repeat=k):
        assign_by_total[sum(w(m) for m in tup)].append(tup)
    egraphs = ext_graphs(k, star=ext_star)
    if ext_edgeless:
        egraphs = {0: [[]]}
    chord_subsets = defaultdict(list)
    chords_all = chord_list(ell)
    for r in range(len(chords_all) + 1):
        for comb in itertools.combinations(chords_all, r):
            if chords_ok(ell, comb):
                chord_subsets[r].append(comb)
    cyc = [tuple(sorted((i, (i + 1) % ell))) for i in range(ell)]
    for e in e_targets:
        extra = e - ell
        for nc, clist in chord_subsets.items():
            if nc > extra:
                continue
            for ncr, alist in assign_by_total.items():
                ne = extra - nc - ncr
                if ne not in egraphs:
                    continue
                for chords in clist:
                    chord_masks = [(1 << a) | (1 << b) for a, b in chords]
                    for assign in alist:
                        if any(cm & am == cm for cm in chord_masks
                               for am in assign):
                            continue
                        for ee in egraphs[ne]:
                            if any(assign[i] & assign[j] for i, j in ee):
                                continue
                            E = list(cyc) + list(chords)
                            for t, am in enumerate(assign):
                                for v in range(ell):
                                    if am >> v & 1:
                                        E.append((v, ell + t))
                            E += [(ell + i, ell + j) for i, j in ee]
                            if alpha_exact(s, E, alpha_target):
                                yield e, E


def dihedral_ext_group(ell, s):
    G = []
    for shift in range(ell):
        for refl in (1, -1):
            cyc = [(refl * i + shift) % ell for i in range(ell)]
            for perm in itertools.permutations(range(ell, s)):
                G.append(cyc + list(perm))
    return G


class Canon:
    """Canonical form under a permutation group (min packed edge mask)."""

    def __init__(self, G, s):
        self.edges = [(i, j) for i in range(s) for j in range(i + 1, s)]
        self.eidx = {e: k for k, e in enumerate(self.edges)}
        inv = []
        for p in G:
            dest = [0] * len(self.edges)
            for k, (a, b) in enumerate(self.edges):
                x, y = p[a], p[b]
                if x > y:
                    x, y = y, x
                dest[k] = self.eidx[(x, y)]
            invrow = [0] * len(self.edges)
            for k, d in enumerate(dest):
                invrow[d] = k
            inv.append(invrow)
        self.inv = np.array(inv)

    def canon(self, E):
        bits = np.zeros(len(self.edges), dtype=np.uint8)
        for a, b in E:
            if a > b:
                a, b = b, a
            bits[self.eidx[(a, b)]] = 1
        packed = np.packbits(bits[self.inv], axis=1)
        return min(row.tobytes() for row in packed)


# ------------------------------------------------------------------- cases
# (name, s, ell, e list, alpha, ext_edgeless, ext_star, allowance)
PRICING_CASES = [
    ("s8 l5", 8, 5, [10, 11, 12, 13], None, False, False, 43),
    ("s8 l7", 8, 7, [12, 13], None, False, False, 43),
    ("s9 l7 a5", 9, 7, [15, 16], 5, False, False, 61),
    ("s9 l5 a5", 9, 5, [15, 16], 5, False, False, 61),
    ("s9 l5 a6", 9, 5, [11, 12, 13], 6, True, False, 61),
    ("s10 l9 a5", 10, 9, [21], 5, False, False, 79),
    ("s10 l7 a5", 10, 7, [21], 5, False, False, 79),
    ("s10 l5 a<=5", 10, 5, [21], (0, 5), False, False, 79),
    ("s10 l5 a7", 10, 5, [14, 15], 7, True, False, 79),
    ("s10 l7 a6", 10, 7, [17, 18, 19], 6, True, False, 79),
    ("s10 l5 a6", 10, 5, [17, 18, 19], 6, False, True, 79),
]
NONE_CASES = [  # (name, s, ell, e list, alpha, ext_edgeless, ext_star)
    ("s8 l5 e14", 8, 5, [14], None, False, False),
    ("s8 l7 e14", 8, 7, [14], None, False, False),
    ("s9 l7 e18-19", 9, 7, [18, 19], None, False, False),
    ("s9 l9 e18-19", 9, 9, [18, 19], None, False, False),
    ("s9 l5 a5 e17", 9, 5, [17], 5, False, False),
    ("s9 l7 a5 e17", 9, 7, [17], 5, False, False),
    ("s10 l7 e22", 10, 7, [22], None, False, False),
    ("s10 l9 e22", 10, 9, [22], None, False, False),
    ("s10 l5 a6 e20-21", 10, 5, [20, 21], 6, False, True),
    ("s10 l7 a6 e20-21", 10, 7, [20, 21], 6, True, False),
]


def generic_checks():
    """Generic pricing bounds q(alpha) and s=8 cycleTypes bounds."""
    print("generic pricing bounds (integer prices, worst row value):")
    ok = True
    for s, alpha, qexp in [(9, 4, 43), (9, 5, 47), (9, 6, 51),
                           (10, 4, 55), (10, 5, 59), (10, 6, 63),
                           (10, 7, 66)]:
        U = [m for m in range(1, 1 << s) if w(m) <= alpha]
        worst = max(row_min_int(U, (1 << r) - 1, (1 << j) - 1)[0]
                    for r in range(s + 1)
                    for j in range(1, min(r, alpha) + 1))
        print(f"  s={s} alpha={alpha}: worst value {worst}, "
              f"q={worst // 2} (expected {qexp})")
        ok = ok and worst // 2 == qexp
    for ell, qexp in [(5, 34), (7, 31)]:
        U = indep(8, [(i, (i + 1) % ell) for i in range(ell)])
        worst = 0
        for J in U:
            rest = [v for v in range(8) if not J >> v & 1]
            for k in range(len(rest) + 1):
                for extra in itertools.combinations(rest, k):
                    Rr = J
                    for v in extra:
                        Rr |= 1 << v
                    worst = max(worst, row_min_int(U, Rr, J)[0])
        print(f"  s=8 cycleTypes ell={ell}: worst value {worst}, "
              f"q={worst // 2} (expected {qexp})")
        ok = ok and worst // 2 == qexp
    return ok


def cap_check():
    """Family-size cap price lambda gives no gain on alpha-class worst
    rows: LP optimum over a,b,lambda>=0 equals the uncapped value."""
    try:
        from scipy.optimize import linprog
        from scipy.sparse import lil_matrix
    except ImportError:
        print("cap check skipped (scipy unavailable)")
        return True
    print("cap-price check (worst alpha-class row, LP over a,b,lambda):")
    ok = True
    for s, alpha, cap in [(9, 6, 17), (10, 6, 16), (10, 7, 16)]:
        # worst row is r=7 (see generic_checks); take its j by search
        U = [m for m in range(1, 1 << s) if w(m) <= alpha]
        r = 7
        j = max(range(1, min(r, alpha) + 1),
                key=lambda jj: row_min_int(U, (1 << r) - 1,
                                           (1 << jj) - 1)[0])
        Rr, J = (1 << r) - 1, (1 << j) - 1
        outside = Rr & ~J
        items = [m for m in U if m & Rr]
        n = 3 + len(items)
        c = np.zeros(n)
        c[0], c[1], c[2] = j * w(outside), j, cap
        c[3:] = 1
        A = lil_matrix((len(items), n))
        rhs = np.zeros(len(items))
        for k, m in enumerate(items):
            A[k, 0] = -w(m & outside)
            A[k, 1] = -1 if m & J else 0
            A[k, 2] = -1
            A[k, 3 + k] = -1
            rhs[k] = -2 * w(m)
        res = linprog(c, A_ub=A.tocsr(), b_ub=rhs,
                      bounds=[(0, None)] * n, method="highs")
        uncapped = row_min_int(U, Rr, J)[0]
        print(f"  s={s} alpha={alpha} cap={cap}: LP value "
              f"{res.fun:.3f} (lambda={res.x[2]:.3f}), uncapped {uncapped}")
        ok = ok and abs(res.fun - uncapped) < 1e-6
    return ok


def _work(task):
    name, s, e, E, allow = task
    ok, worst, row = pricing_bound_fast(s, E, allow - e)
    return name, e, ok, worst, row, E


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    t_start = time.time()
    allok = generic_checks() and cap_check()

    print("no-model checks:")
    for name, s, ell, es, alpha, edgeless, star in NONE_CASES:
        cnt = Counter(e for e, _ in
                      gen_models(s, ell, es, alpha, edgeless, star))
        print(f"  {name}: labelled {dict(sorted(cnt.items())) or 'none'}")
        allok = allok and not cnt

    tasks = []
    for name, s, ell, es, alpha, edgeless, star, allow in PRICING_CASES:
        C = Canon(dihedral_ext_group(ell, s), s)
        reps, cnt = {}, Counter()
        for e, E in gen_models(s, ell, es, alpha, edgeless, star):
            cnt[e] += 1
            reps.setdefault((e, C.canon(E)), E)
        print(f"{name}: labelled {dict(sorted(cnt.items()))}, orbits "
              f"{dict(sorted(Counter(e for e, _ in reps).items()))}",
              flush=True)
        tasks += [(name, s, e, E, allow) for (e, _), E in reps.items()]
    print(f"total orbit models to price: {len(tasks)}", flush=True)

    results = defaultdict(list)
    if args.jobs > 1:
        with Pool(args.jobs) as pool:
            for name, e, ok, worst, row, E in pool.imap_unordered(
                    _work, tasks, chunksize=2):
                results[(name, e)].append((ok, worst, row, E))
                if not ok:
                    print("FAIL", name, e, worst, row, E, flush=True)
    else:
        for task in tasks:
            name, e, ok, worst, row, E = _work(task)
            results[(name, e)].append((ok, worst, row, E))
            if not ok:
                print("FAIL", name, e, worst, row, E, flush=True)

    for name, s, ell, es, alpha, edgeless, star, allow in PRICING_CASES:
        for e in es:
            rs = results.get((name, e), [])
            if not rs:
                print(f"{name} e={e}: no models")
                allok = False
                continue
            worst = max(r[1] for r in rs)
            ok = all(r[0] for r in rs)
            allok = allok and ok
            print(f"{name} e={e}: orbits={len(rs)} worst row value "
                  f"{worst}, surplus<={worst // 2}, "
                  f"e+surplus<={e + worst // 2} (allowance {allow}) "
                  f"{'OK' if ok else 'FAIL'}")
    print(f"{'ALL OK: n=45 closed (s=8,9,10 within allowance)' if allok else 'SOME CHECKS FAILED'}"
          f"  [{time.time() - t_start:.0f}s]")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
