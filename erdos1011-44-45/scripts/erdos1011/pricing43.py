#!/usr/bin/env python3
"""n=43 joint certificates for Erdos #1011 residual cases s=8,9,10.

Conclusion checked by this script: e(R) + surplus <= allowance(43,s)
for s=8 (41), s=9 (58), s=10 (75).  Together with the Agrawal/Kitamura
reduction (s<=6 and s>=12 excluded for every n, s=7 bound 21 <= 23,
s=11 degree-average excluded at n=43 since 43*32=1376 < 4*348) this
gives M_5(43) <= floor(37^2/4)+5 = 347 at the level of a computation
certificate, matching the blow-up construction with 347 edges.
Lean formalisation and novelty re-check are NOT done here.

Method: coverage+slack refined pricing as in pricing44.py (non-full
tight-union rows may use value <= 2q+2 because coverage forces
slack >= 1; full rows need value <= 2q+1), with the priced model
ranges extended one edge level below pricing44.  That alone closes
every branch except six s=8 orbit models, each short by exactly 1:

  * ell=5, e=9: 2 of 33 orbits (refined surplus <= 33, need 32);
  * ell=5, e=13: both orbits (refined <= 29, need 28);
  * ell=7, e=13: both orbits (refined <= 29, need 28).

The extra structure that closes these is rainbow (every proper
3-colouring of R has a rainbow support on each side; Agrawal
exists_rainbow_support).  Family-size caps and ab imbalance are not
needed (the bound is split-independent, as in pricing44).

Rainbow obstructions for the six models (checked below):
  * e=13 models: each has a proper 3-colouring with NO rainbow
    independent set at all, contradicting rainbow existence.  Such R
    cannot occur as a residual graph.  (This is the dense-residual
    exclusion; pricing45/44 priced these models instead.)
  * ell=5, e=9 models: R has an isolated vertex x, the only bad
    pricing rows have tight union Rr = R \\ {x}, and every proper
    3-colouring of R \\ {x} has no rainbow independent set.  Hence:
    if the tight union is full, weight(P) <= 32 by the full rows;
    if it is non-full and not R \\ {x}, weight(P) <= 33 and coverage
    slack >= 1 gives surplus <= 32; if it is R \\ {x}, then
    weight(P) <= 34 and slack >= 1, and surplus = 33 would force
    weight(P) = 34 and slack = 1, i.e. a unique non-tight B support
    J0, the only B support containing x.  But a rainbow B support
    must contain x (none lies in R \\ {x}), so J0 is rainbow for
    every proper 3-colouring of R; recolouring the isolated vertex
    x through all three colours forces J0 \\ {x} to contain all
    three colours, a rainbow independent set in R \\ {x},
    contradiction.  So slack >= 2 in this case and surplus <= 32.

Coverage of cases (R triangle-free non-bipartite, odd cycle ell,
alpha=alpha(R) <= s-(ell+1)/2; e(R) maxima: pentagon bound for
ell=5, no-model enumerations for ell=7,9; exterior restrictions for
large alpha as in pricing45.py).  Generic refined bounds are
pricing44's, rechecked here:
  s=8 (allow 41): ell=5 generic q=33, e<=8; priced e=9..12
    (e=9 with the rainbow exception above); e=13 rainbow-excluded;
    e=14 no models.  ell=7 generic q=30, e<=11; priced e=12;
    e=13 rainbow-excluded; e=14 no models.
  s=9 (allow 58): alpha<=4 generic q=42, e<=16; priced e=17
    (ell=5,7,9).  alpha=5 generic q=46, e<=12; priced e=13..16
    (ell=5,7; ell=9 forces alpha<=4); e=17 no models.
    alpha=6 (ell=5, exterior edgeless) universe q=47, e<=11;
    priced e=12,13 (e<=13 as exterior edgeless).
  s=10 (allow 75): alpha<=4 generic q=54, e<=21.  alpha=5:
    ell=9 universe q=55, e<=20, priced e=21; ell=5,7 generic
    q=58, e<=17, priced e=18..21.  alpha=6: ell=5 exterior star
    universe q=54, e<=21; ell=7 exterior edgeless universe q=59,
    e<=16, priced e=17..19, e=20,21 no models.  alpha=7 (ell=5,
    exterior edgeless) universe q=63, e<=12, priced e=13..15
    (e<=15 as exterior edgeless).

Universes and model enumeration are as in pricing44.py/pricing45.py
(orbit representatives under dihedral x exterior permutations; all
bounds and the rainbow obstructions are isomorphism-invariant).

Runtime: several minutes on 4 cores (python3 pricing43.py [--jobs N]);
the s=10 ell=5 alpha=5 enumeration and the ~2200 orbit pricing
checks dominate.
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
import pricing44 as p44


def rainbow_sets(s, E, col):
    """Independent sets meeting all three colours of col."""
    return [I for I in p.indep(s, E)
            if len({col[v] for v in range(s) if I >> v & 1}) == 3]


def proper_colourings(s, E):
    for col in itertools.product(range(3), repeat=s):
        if all(col[i] != col[j] for i, j in E):
            yield col


def rainbow_obstruction_colouring(s, E):
    """A proper 3-colouring with no rainbow independent set, or None.
    Such an R cannot be a residual graph (rainbow support must exist)."""
    for col in proper_colourings(s, E):
        if not rainbow_sets(s, E, col):
            return col
    return None


def exceptional_e9_check(s, E, need):
    """Rainbow-slack exception for the s=8 ell=5 e=9 failing orbits.

    Returns (ok, x) where x is an isolated vertex such that every bad
    pricing row (value above the refined threshold for surplus<=need)
    has tight union = full \\ {x}, and every proper 3-colouring of
    R \\ {x} has no rainbow independent set.  See module docstring
    for why this gives surplus <= need.
    """
    U = p.indep(s, E)
    full = (1 << s) - 1
    deg = [0] * s
    for i, j in E:
        deg[i] += 1
        deg[j] += 1
    bad_Rr = set()
    for J in U:
        rest = [v for v in range(s) if not J >> v & 1]
        for k in range(len(rest) + 1):
            for extra in itertools.combinations(rest, k):
                Rr = J
                for v in extra:
                    Rr |= 1 << v
                val, _ = p.row_min_int(U, Rr, J)
                thresh = 2 * need + 1 if Rr == full else 2 * need + 2
                if val > thresh:
                    bad_Rr.add(Rr)
    for x in range(s):
        if deg[x] != 0 or bad_Rr != {full ^ (1 << x)}:
            continue
        verts = [v for v in range(s) if v != x]
        pos = {v: i for i, v in enumerate(verts)}
        E2 = [(pos[i], pos[j]) for i, j in E if i != x and j != x]
        cols = list(proper_colourings(s - 1, E2))
        if cols and all(not rainbow_sets(s - 1, E2, col) for col in cols):
            return True, x
    return False, None


# (label, s, universe, refined q) -- pricing44 generic bounds, rechecked
GENERIC_CHECKS = p44.GENERIC_CHECKS

# (name, s, ell, e list, alpha, ext_edgeless, ext_star, allowance)
PRICING_CASES = [
    ("s8 l5", 8, 5, [9, 10, 11, 12], None, False, False, 41),
    ("s8 l7", 8, 7, [12], None, False, False, 41),
    ("s9 l5 a<=4", 9, 5, [17], (0, 4), False, False, 58),
    ("s9 l7 a<=4", 9, 7, [17], (0, 4), False, False, 58),
    ("s9 l9 a<=4", 9, 9, [17], (0, 4), False, False, 58),
    ("s9 l5 a5", 9, 5, [13, 14, 15, 16], 5, False, False, 58),
    ("s9 l7 a5", 9, 7, [13, 14, 15, 16], 5, False, False, 58),
    ("s9 l5 a6", 9, 5, [12, 13], 6, True, False, 58),
    ("s10 l9 a5", 10, 9, [21], 5, False, False, 75),
    ("s10 l7 a5", 10, 7, [18, 19, 20, 21], 5, False, False, 75),
    ("s10 l5 a5", 10, 5, [18, 19, 20, 21], 5, False, False, 75),
    ("s10 l7 a6", 10, 7, [17, 18, 19], 6, True, False, 75),
    ("s10 l5 a7", 10, 5, [13, 14, 15], 7, True, False, 75),
]
# dense s=8 models excluded by a rainbow-obstruction colouring
RAINBOW_CASES = [
    ("s8 l5 e13 rainbow", 8, 5, [13], None, False, False),
    ("s8 l7 e13 rainbow", 8, 7, [13], None, False, False),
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
    ("s10 l7 a6 e20-21", 10, 7, [20, 21], 6, True, False),
]


def _work(task):
    name, s, e, E, allow = task
    need = allow - e
    ok, wnf, wf, fail = p44.refined_check(s, p.indep(s, E), need)
    if ok:
        return name, e, "priced", wnf, wf, E
    if name == "s8 l5" and e == 9:
        exc, x = exceptional_e9_check(s, E, need)
        if exc:
            return name, e, f"rainbow-exception(x={x})", wnf, wf, E
    return name, e, "FAIL", wnf, wf, E


def orbit_reps(s, ell, es, alpha, edgeless, star):
    C = p.Canon(p.dihedral_ext_group(ell, s), s)
    reps, cnt = {}, Counter()
    for e, E in p.gen_models(s, ell, es, alpha, edgeless, star):
        cnt[e] += 1
        reps.setdefault((e, C.canon(E)), E)
    return reps, cnt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    t_start = time.time()
    allok = True

    print("generic/universe refined bounds (coverage+slack):")
    for label, s, make_U, q in GENERIC_CHECKS:
        U = make_U()
        ok, wnf, wf, fail = p44.refined_check(s, U, q)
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

    print("rainbow-excluded dense models:")
    for name, s, ell, es, alpha, edgeless, star in RAINBOW_CASES:
        reps, cnt = orbit_reps(s, ell, es, alpha, edgeless, star)
        cols = [rainbow_obstruction_colouring(s, E) for E in reps.values()]
        ok = bool(reps) and all(c is not None for c in cols)
        allok = allok and ok
        print(f"  {name}: labelled {dict(sorted(cnt.items()))}, "
              f"orbits {len(reps)}, obstruction colourings {cols} "
              f"{'OK' if ok else 'FAIL'}", flush=True)

    tasks = []
    for name, s, ell, es, alpha, edgeless, star, allow in PRICING_CASES:
        reps, cnt = orbit_reps(s, ell, es, alpha, edgeless, star)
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
                if r[2] == "FAIL":
                    print("FAIL", r, flush=True)
    else:
        for task in tasks:
            r = _work(task)
            results[(r[0], r[1])].append(r)
            if r[2] == "FAIL":
                print("FAIL", r, flush=True)

    for name, s, ell, es, alpha, edgeless, star, allow in PRICING_CASES:
        for e in es:
            rs = results.get((name, e), [])
            if not rs:
                print(f"{name} e={e}: no models")
                allok = False
                continue
            ok = all(r[2] != "FAIL" for r in rs)
            allok = allok and ok
            exc = sum(1 for r in rs if r[2].startswith("rainbow"))
            print(f"{name} e={e}: orbits={len(rs)}"
                  f"{f' rainbow-exceptions={exc}' if exc else ''} "
                  f"surplus<={allow - e}, e+surplus<={allow} "
                  f"{'OK' if ok else 'FAIL'}")
    print(f"{'ALL OK: n=43 closed (s=8,9,10 within allowance)' if allok else 'SOME CHECKS FAILED'}"
          f"  [{time.time() - t_start:.0f}s]")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
