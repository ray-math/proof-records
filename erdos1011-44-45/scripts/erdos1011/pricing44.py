#!/usr/bin/env python3
"""n=44 joint certificates for Erdos #1011 residual cases s=8,9,10.

Conclusion checked by this script: e(R) + surplus <= allowance(44,s)
for s=8 (42), s=9 (60), s=10 (77).  Together with the Agrawal/Kitamura
reduction (s<=6 and s>=12 excluded for every n, s=7 bound 21 <= 24,
s=11 degree-average excluded at n=44 since 44*33=1452 < 4*367) this
gives M_5(44) <= floor(38^2/4)+5 = 366 at the level of a computation
certificate, matching the blow-up construction with 366 edges.
Lean formalisation and novelty re-check are NOT done here.

The new ingredient over pricing45.py is coverage + slack.

Pricing recap (Agrawal UniformPacking.supportSurplus_le_of_values and
PackingSurplus.supportSurplus_le_weight_sub_slack): for support
families A,B (distinct nonempty residual neighbourhoods on the two
sides) satisfying DegreeCompatible, choose P subseteq A minimal with
every J in B hit by at least |J| members of P.  Then

    surplus(A,B) <= weight(P) - slack(P,B),
    slack(P,B) = sum_{J in B} (hits_P(J) - |J|) >= 0,

and weight(P) is bounded by pricing: with R = union of the tight
members of B (hits_P(J)=|J|) and J a largest tight member,
2*weight(P) <= value(U,R,J,a,b) for any prices a,b, where U is any
universe containing A,B and value is as in pricing45.py.

Coverage: the extremal graph H is edge-maximal triangle-free (adding
any nonedge either creates a triangle or gives a larger triangle-free
chi>=5 graph).  For a residual vertex x, the nonedge v-x (v = second
endpoint of the extremal edge) has a common neighbour, which must lie
on side B; hence every residual vertex lies in some B support:
union(B) = all residual vertices.  (Same for A, not needed here.)

Therefore, if the tight union R is not everything, some B support
containing a vertex outside R is non-tight, so slack >= 1 and
surplus <= weight(P)-1.  If R is everything, slack may be 0 but then
only the full row (R = full set) is needed.  Hence surplus <= q as
soon as prices exist with

    value(U,R,J) <= 2q+2  for all non-full rows (R,J), J in U, J <= R,
    value(U,full,J) <= 2q+1  for all J in U.

This "refined" bound is exactly one better than the plain pricing
bound on every generic class below, because the worst plain rows have
|R|=7 (non-full) while full rows are much cheaper.  Family-size caps
give no gain (cap price lambda=0 is LP-optimal even on the six
s=8 models where plain pricing fails at n=44, checked separately),
rainbow is not needed, and the bound is independent of the side split
a,b, so ab imbalance is not needed either.

Coverage of cases (R triangle-free non-bipartite, odd cycle ell,
alpha=alpha(R) <= s-(ell+1)/2; e(R) maxima as in pricing45.py:
pentagon bound for ell=5, no-model enumerations for ell=7,9):

  s=8 (allow 42): ell=5 refined q=33, e<=9; priced models e=10..13.
    ell=7 refined q=30, e<=11; priced e=12,13; e=14 no models.
  s=9 (allow 60): alpha<=4 refined 42, e<=17 (total 59).
    alpha=5 refined 46, e<=14; priced e=15,16 (ell=5,7); e=17 none.
    alpha=6: ell=5, exterior edgeless, universe refined 47, e<=13.
  s=10 (allow 77): alpha<=4 refined 54, e<=21 (total 75).
    alpha=5: ell=9 universe refined 55, e<=21 (total 76);
      ell=5,7 refined 58, e<=19; priced e=20,21.
    alpha=6: ell=5 exterior star, universe refined 54, e<=21 (75);
      ell=7 exterior edgeless, universe refined 59, e<=18;
      priced e=19; e=20,21 no models.
    alpha=7: ell=5 exterior edgeless, universe refined 63, e<=14;
      priced e=15 (e<=15 as exterior edgeless).

Universes: alpha classes use U={nonempty sets of size<=alpha};
cycle/universe cases relabel R so the odd cycle is 0..ell-1 and use
independent sets of the cycle plus the stated exterior graph (extra
edges of R only remove supports).  Exterior restrictions for large
alpha are as in pricing45.py (an alpha-set must contain almost all
exterior vertices).  Model enumeration/pricing machinery is imported
from pricing45.py; models are orbit representatives under
dihedral x exterior permutations, and the refined bound is
isomorphism-invariant.

Runtime: a few minutes on 4 cores (python3 pricing44.py [--jobs N]).
"""
import argparse
import itertools
import os
import sys
import time
from collections import Counter, defaultdict
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pricing45 as p
import numpy as np


def refined_check(s, U, need):
    """Certify surplus <= need via coverage+slack refined pricing.

    Returns (ok, worst_nonfull, worst_full, fail_row) where the worst
    values are the largest certified row values of each kind.
    """
    alpha = max(p.w(m) for m in U)
    cand = p.candidate_prices(s, alpha)
    Uarr = np.array(U, dtype=np.int64)
    sizes = np.array([p.w(m) for m in U], dtype=np.int64)
    full = (1 << s) - 1
    worst_nf, worst_f, fail = 0, 0, None
    for J in U:
        j = p.w(J)
        rest = [v for v in range(s) if not J >> v & 1]
        omasks = []
        for k in range(len(rest) + 1):
            for extra in itertools.combinations(rest, k):
                o = 0
                for v in extra:
                    o |= 1 << v
                omasks.append(o)
        Oarr = np.array(omasks, dtype=np.int64)
        osizes = p.POPCOUNT[Oarr]
        u = p.POPCOUNT[Oarr[:, None] & Uarr[None, :]]
        v = (Uarr & J) != 0
        for osize in range(len(rest) + 1):
            idx = np.where(osizes == osize)[0]
            if len(idx) == 0:
                continue
            pairs = cand.get((j + osize, j), [(0, 0)])
            ug = u[idx]
            best = None
            for (a, b) in pairs:
                excess = np.maximum(0, (2 * sizes - b * v)[None, :] - a * ug)
                excess[(ug == 0) & (~v)[None, :]] = 0
                vals = j * (b + a * osize) + excess.sum(axis=1)
                best = vals if best is None else np.minimum(best, vals)
            for t, oi in enumerate(idx):
                val = int(best[t])
                Rr = J | int(Oarr[oi])
                thresh = 2 * need + 1 if Rr == full else 2 * need + 2
                if val > thresh:  # exact fallback for this row
                    val, ab = p.row_min_int(U, Rr, J)
                    if val > thresh:
                        return False, worst_nf, worst_f, (Rr, J, val, ab)
                if Rr == full:
                    worst_f = max(worst_f, val)
                else:
                    worst_nf = max(worst_nf, val)
    return True, worst_nf, worst_f, fail


def alpha_universe(s, alpha):
    return [m for m in range(1, 1 << s) if p.w(m) <= alpha]


def cycle_universe(s, ell, ext_edges=(), alpha_cap=None):
    E = [(i, (i + 1) % ell) for i in range(ell)] + list(ext_edges)
    U = p.indep(s, E)
    if alpha_cap is not None:
        U = [m for m in U if p.w(m) <= alpha_cap]
    return U


# (label, s, universe, refined q)
GENERIC_CHECKS = [
    ("s8 cycle5", 8, lambda: cycle_universe(8, 5), 33),
    ("s8 cycle7", 8, lambda: cycle_universe(8, 7), 30),
    ("s9 alpha<=4", 9, lambda: alpha_universe(9, 4), 42),
    ("s9 alpha=5", 9, lambda: alpha_universe(9, 5), 46),
    ("s9 l5 ext-edgeless (a6)", 9, lambda: cycle_universe(9, 5), 47),
    ("s10 alpha<=4", 10, lambda: alpha_universe(10, 4), 54),
    ("s10 alpha=5", 10, lambda: alpha_universe(10, 5), 58),
    ("s10 l9 alpha<=5", 10, lambda: cycle_universe(10, 9, alpha_cap=5), 55),
    ("s10 l7 ext-edgeless (a6)", 10, lambda: cycle_universe(10, 7), 59),
    ("s10 l5 ext-star (a6)", 10,
     lambda: cycle_universe(10, 5, [(9, i) for i in range(5, 9)]), 54),
    ("s10 l5 ext-edgeless (a7)", 10, lambda: cycle_universe(10, 5), 63),
]

# (name, s, ell, e list, alpha, ext_edgeless, ext_star, allowance)
PRICING_CASES = [
    ("s8 l5", 8, 5, [10, 11, 12, 13], None, False, False, 42),
    ("s8 l7", 8, 7, [12, 13], None, False, False, 42),
    ("s9 l7 a5", 9, 7, [15, 16], 5, False, False, 60),
    ("s9 l5 a5", 9, 5, [15, 16], 5, False, False, 60),
    ("s10 l7 a5", 10, 7, [20, 21], 5, False, False, 77),
    ("s10 l5 a5", 10, 5, [20, 21], 5, False, False, 77),
    ("s10 l7 a6", 10, 7, [19], 6, True, False, 77),
    ("s10 l5 a7", 10, 5, [15], 7, True, False, 77),
]
NONE_CASES = [  # (name, s, ell, e list, alpha, ext_edgeless, ext_star)
    ("s8 l7 e14", 8, 7, [14], None, False, False),
    ("s9 l7 e18-19", 9, 7, [18, 19], None, False, False),
    ("s9 l9 e18-19", 9, 9, [18, 19], None, False, False),
    ("s9 l5 a5 e17", 9, 5, [17], 5, False, False),
    ("s9 l7 a5 e17", 9, 7, [17], 5, False, False),
    ("s10 l7 e22", 10, 7, [22], None, False, False),
    ("s10 l9 e22", 10, 9, [22], None, False, False),
    ("s10 l7 a6 e20-21", 10, 7, [20, 21], 6, True, False),
]


def _work(task):
    name, s, e, E, allow = task
    ok, wnf, wf, fail = refined_check(s, p.indep(s, E), allow - e)
    return name, e, ok, wnf, wf, fail, E


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    t_start = time.time()
    allok = True

    print("generic/universe refined bounds (coverage+slack):")
    for label, s, make_U, q in GENERIC_CHECKS:
        U = make_U()
        ok, wnf, wf, fail = refined_check(s, U, q)
        allok = allok and ok
        print(f"  {label}: |U|={len(U)} surplus<={q} "
              f"(worst nonfull row {wnf}<= {2*q+2}, full row {wf}<= {2*q+1})"
              f" {'OK' if ok else 'FAIL ' + str(fail)}", flush=True)

    print("no-model checks:")
    for name, s, ell, es, alpha, edgeless, star in NONE_CASES:
        cnt = Counter(e for e, _ in
                      p.gen_models(s, ell, es, alpha, edgeless, star))
        print(f"  {name}: labelled {dict(sorted(cnt.items())) or 'none'}",
              flush=True)
        allok = allok and not cnt

    tasks = []
    for name, s, ell, es, alpha, edgeless, star, allow in PRICING_CASES:
        C = p.Canon(p.dihedral_ext_group(ell, s), s)
        reps, cnt = {}, Counter()
        for e, E in p.gen_models(s, ell, es, alpha, edgeless, star):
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
            for r in pool.imap_unordered(_work, tasks, chunksize=2):
                results[(r[0], r[1])].append(r)
                if not r[2]:
                    print("FAIL", r, flush=True)
    else:
        for task in tasks:
            r = _work(task)
            results[(r[0], r[1])].append(r)
            if not r[2]:
                print("FAIL", r, flush=True)

    for name, s, ell, es, alpha, edgeless, star, allow in PRICING_CASES:
        for e in es:
            rs = results.get((name, e), [])
            if not rs:
                print(f"{name} e={e}: no models")
                allok = False
                continue
            ok = all(r[2] for r in rs)
            allok = allok and ok
            print(f"{name} e={e}: orbits={len(rs)} worst nonfull row "
                  f"{max(r[3] for r in rs)}, full row {max(r[4] for r in rs)}, "
                  f"surplus<={allow - e}, e+surplus<={allow} "
                  f"{'OK' if ok else 'FAIL'}")
    print(f"{'ALL OK: n=44 closed (s=8,9,10 within allowance)' if allok else 'SOME CHECKS FAILED'}"
          f"  [{time.time() - t_start:.0f}s]")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
