#!/usr/bin/env python3
"""n=42 joint certificates for Erdos #1011 residual cases s=8,9,10.

Conclusion checked by this script: e(R) + surplus <= allowance(42,s)
for s=8 (40), s=9 (57), s=10 (73).  Together with the Agrawal/Kitamura
reduction (s<=6 and s>=12 excluded for every n, s=7 bound 21 <= 23,
s=11 degree-average excluded at n=42 since 42*31=1302 < 4*330) this
gives M_5(42) <= floor(36^2/4)+5 = 329 at the level of a computation
certificate, matching the blow-up construction with 329 edges.
Lean formalisation and novelty re-check are NOT done here.

Method: coverage+slack refined pricing as in pricing44.py/pricing43.py,
with the priced model ranges extended (s=9 and s=10 alpha>=6 branches
close by pricing alone once the range is extended one/two edge levels;
s=10 alpha=5 is priced from e=16 up), plus two strengthenings that
close the remaining s=8 models:

1. Parity.  In the pricing44 setup P subseteq A is a minimal family
   with hits_P(J) >= |J| for all J in B, weight(P) = sum_{I in P} |I|
   and slack(P,B) = sum_{J in B} (hits_P(J)-|J|) are integers,
   surplus <= weight(P) - slack(P,B), and 2*weight(P) <= value(U,S,J)
   for S = union of the tight members of B and J a largest tight
   member.  Hence a non-full row only needs value <= 2q+3 (not 2q+2):
   weight(P) <= q+1 and coverage gives slack >= 1.  A full row needs
   value <= 2q+1 as before.

2. Rainbow slack.  Let S be a non-full tight union for which some row
   value exceeds 2q+3, so weight(P) <= floor(value/2) and a slack
   bound > 1 is needed.  Write F for the non-tight members of B;
   slack >= |F| (each non-tight term is a positive integer), and
   coverage forces full\\S subseteq union(F).  Call a proper
   3-colouring of R critical (for S) if no independent set contained
   in S is rainbow.  For a critical colouring, the rainbow B-support
   whose existence is guaranteed by the rainbow condition
   (Agrawal exists_rainbow_support) cannot be tight or contained in
   S, so it lies in F and is rainbow.  Thus F is a family of
   independent sets, none contained in S, covering full\\S, whose
   rainbow colourings cover all critical colourings.  This script
   checks computationally whether such a family of size <= 1 or <= 2
   exists; if not, slack >= 2 resp. slack >= 3.  The special case
   S = full with a critical colouring is a colouring with no rainbow
   independent set at all, which excludes R as a residual graph
   (the rainbow exclusion already used for s=8, e=13 in pricing43.py,
   here also excluding the s=8, e=10 and e=12 models that pricing
   alone misses by one).

   In s=8 the only models not closed by parity pricing or rainbow
   exclusion are four with an isolated vertex (ell=5, e=8: two orbits;
   e=9: two orbits); for each bad tight union S the check above gives
   slack >= 3, which is exactly enough (weight(P) <= 34, need
   surplus <= 32 resp. 31).  (Human-readable reason: S misses the
   isolated vertex x, some colouring of R\\{x} has no rainbow
   independent set, and recolouring x through the three colours then
   forces three distinct non-tight B-supports containing x.)

Coverage of cases (R triangle-free non-bipartite, odd cycle ell,
alpha=alpha(R) <= s-(ell+1)/2; e(R) maxima: pentagon bound for
ell=5, no-model enumerations for ell=7,9; exterior restrictions for
large alpha as in pricing45.py).  Generic refined bounds are
pricing44's, rechecked here:
  s=8 (allow 40): ell=5 generic q=33, e<=7; models e=8..13 priced /
    rainbow-checked; e=14 no models.  ell=7 generic q=30, e<=10;
    models e=11..13; e=14 no models.
  s=9 (allow 57): alpha<=4 generic q=42, e<=15; models e=16,17
    (ell=5,7,9).  alpha=5 generic q=46, e<=11; models e=12..16
    (ell=5,7; ell=9 forces alpha<=4); e=17 no models.
    alpha=6 (ell=5, exterior edgeless) universe q=47, e<=10;
    models e=11..13.
  s=10 (allow 73): alpha<=4 generic q=54, e<=19; models e=20
    (ell=5,7,9), e=21 no alpha<=4 models.  alpha=5: ell=9 universe
    q=55, e<=18, models e=19..21; ell=5,7 generic q=58, e<=15,
    models e=16..21.  alpha=6: ell=5 exterior star universe q=54,
    e<=19, e=20,21 no models; ell=7 exterior edgeless universe
    q=59, e<=14, models e=15..19, e=20,21 no models.
    alpha=7 (ell=5, exterior edgeless) universe q=63, e<=10;
    models e=11..15.

Family-size caps and ab imbalance are not needed (the bound is
split-independent, as in pricing44/43).

Implementation notes: models are orbit representatives under
dihedral x exterior permutations (all bounds and the rainbow checks
are isomorphism-invariant), computed with a batched canonical form.
Enumeration only generates exterior neighbourhood assignments in
nondecreasing order: permuting exterior vertices sorts the assignment
without changing the orbit, so every orbit is still represented
(the counts printed are for this reduced enumeration, not labelled
models).  Pricing rows are evaluated for all (S,J) at once via a histogram over
(|I cap (S\\J)|, [I meets J], |I|) classes and candidate prices near
the alpha-class optimum, with exact integer-price fallback
(pricing45.row_min_int; its grid a<17, b<29 contains an optimum since
a,b > 2*alpha only increase the row value) for any row the candidates
do not certify.  Bad rows are then handled by the rainbow-slack check.

Runtime: about 9 minutes on 4 cores (python3 pricing42.py [--jobs N]);
the s=10 alpha=5 orbit pricing (10,331 of 12,419 models) dominates.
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
import numpy as np


# ------------------------------------------------------------ fast pricing
def bad_rows(s, U, need):
    """Rows (S,J,value,prices) whose exact min row value exceeds the
    parity-refined threshold (2*need+1 if S full else 2*need+3).
    Returns (bad, worst_candidate_value)."""
    alpha = max(p.w(m) for m in U)
    cand = p.candidate_prices(s, alpha)
    full = (1 << s) - 1
    Js, Os = [], []
    for J in U:
        rest = [v for v in range(s) if not J >> v & 1]
        submasks = [0]
        for v in rest:
            submasks += [m | (1 << v) for m in submasks]
        Js += [J] * len(submasks)
        Os += submasks
    Jarr = np.array(Js, dtype=np.int64)
    Oarr = np.array(Os, dtype=np.int64)
    cj = p.POPCOUNT[Jarr]
    co = p.POPCOUNT[Oarr]
    r = cj + co
    Uarr = np.array(U, dtype=np.int64)
    sizes = np.array([p.w(m) for m in U], dtype=np.int64)
    # histogram over classes (u, v, |I|), u=|I cap O|, v=[I meets J]
    nclass = (alpha + 1) * 2 * (alpha + 1)
    hist = np.zeros((len(Jarr), nclass), dtype=np.int64)
    chunk = 2000
    for st in range(0, len(Jarr), chunk):
        en = min(len(Jarr), st + chunk)
        u = p.POPCOUNT[Oarr[st:en, None] & Uarr[None, :]]
        v = ((Jarr[st:en, None] & Uarr[None, :]) != 0).astype(np.int64)
        cls = (u * 2 + v) * (alpha + 1) + sizes[None, :]
        idx = (np.arange(en - st)[:, None] * nclass + cls).ravel()
        hist[st:en] = np.bincount(
            idx, minlength=(en - st) * nclass).reshape(en - st, nclass)
    classes = [(u, v, sz) for u in range(alpha + 1) for v in range(2)
               for sz in range(alpha + 1)]
    best = np.full(len(Jarr), 10 ** 9, dtype=np.int64)
    for rr in range(s + 1):
        for jj in range(1, alpha + 1):
            rows = np.where((r == rr) & (cj == jj))[0]
            if len(rows) == 0:
                continue
            h = hist[rows]
            for a, b in cand.get((rr, jj), [(0, 0)]):
                exc = np.array(
                    [0 if (u == 0 and v == 0)
                     else max(0, 2 * sz - a * u - b * v)
                     for u, v, sz in classes], dtype=np.int64)
                vals = jj * (b + a * (rr - jj)) + h @ exc
                best[rows] = np.minimum(best[rows], vals)
    thresh = np.where((Jarr | Oarr) == full, 2 * need + 1, 2 * need + 3)
    bad = []
    for i in np.where(best > thresh)[0]:
        S = int(Jarr[i] | Oarr[i])
        J = int(Jarr[i])
        val, ab = p.row_min_int(U, S, J)
        if val > thresh[i]:
            bad.append((S, J, val, ab))
    return bad, int(best.max())


# ---------------------------------------------------------- rainbow slack
def proper_colourings(s, E):
    adj = [[] for _ in range(s)]
    for i, j in E:
        adj[i].append(j)
        adj[j].append(i)
    order = sorted(range(s), key=lambda v: -len(adj[v]))
    col = [-1] * s
    out = []

    def rec(k):
        if k == s:
            out.append(tuple(col))
            return
        v = order[k]
        used = {col[u] for u in adj[v] if col[u] >= 0}
        for c in range(3):
            if c not in used:
                col[v] = c
                rec(k + 1)
                col[v] = -1

    rec(0)
    return out


class RainbowData:
    """Proper 3-colourings of R and, for each independent set I, the
    bitmask (over colourings) of colourings where I is rainbow."""

    def __init__(self, s, E, U):
        cols = proper_colourings(s, E)
        self.n = len(cols)
        self.U = U
        self.mask = {}
        if not cols:
            return
        colarr = np.array(cols, dtype=np.int64)
        for I in U:
            verts = [v for v in range(s) if I >> v & 1]
            if len(verts) < 3:
                self.mask[I] = 0
                continue
            sub = colarr[:, verts]
            m = ((sub == 0).any(1) & (sub == 1).any(1)
                 & (sub == 2).any(1))
            self.mask[I] = int.from_bytes(np.packbits(m).tobytes(), "big")
        self.allbits = int.from_bytes(
            np.packbits(np.ones(self.n, dtype=bool)).tobytes(), "big")

    def critical_mask(self, S):
        """Colourings with no rainbow independent set contained in S."""
        crit = self.allbits
        for I in self.U:
            if I & ~S == 0:
                crit &= ~self.mask[I]
                if not crit:
                    break
        return crit

    def slack_bound(self, s, S):
        """Lower bound on slack(P,B) when the tight union is S
        (non-full), via the critical-colouring covering check."""
        full = (1 << s) - 1
        T = full & ~S
        crit = self.critical_mask(S)
        if not crit:
            return 1  # coverage only
        cands = []
        for J in self.U:
            if J & ~S == 0:
                continue
            m = self.mask[J] & crit
            if m:
                cands.append((J, m))
        for J, m in cands:
            if m == crit and (J & T) == T:
                return 1
        # prune dominated candidates (mask and T-coverage both subset
        # of a kept candidate's): replacing a dominated member of a
        # covering pair by its dominator still covers.
        kept = []
        for J, m in sorted(cands, key=lambda jm: -bin(jm[1]).count("1")):
            if any((m | km) == km and ((J & T) | (kJ & T)) == (kJ & T)
                   for kJ, km in kept):
                continue
            kept.append((J, m))
        for i in range(len(kept)):
            Ji, mi = kept[i]
            for j in range(i, len(kept)):
                Jj, mj = kept[j]
                if (mi | mj) == crit and ((Ji | Jj) & T) == T:
                    return 2
        return 3


def model_check(s, E, need):
    """Certify surplus <= need for residual model E.
    Returns (ok, outcome) with outcome in
    {'priced', 'rainbow-excluded', 'rainbow-slack', 'FAIL'}."""
    U = p.indep(s, E)
    full = (1 << s) - 1
    bad, _ = bad_rows(s, U, need)
    if not bad:
        return True, "priced"
    rd = RainbowData(s, E, U)
    if rd.n == 0 or rd.critical_mask(full):
        # a proper 3-colouring with no rainbow independent set (or R
        # not 3-colourable): R cannot be a residual graph
        return True, "rainbow-excluded"
    byS = defaultdict(int)
    for S, J, val, ab in bad:
        byS[S] = max(byS[S], val // 2)  # weight(P) <= floor(value/2)
    for S, wmax in byS.items():
        if S == full:
            if wmax > need:  # slack may be 0 for full tight union
                return False, "FAIL"
            continue
        if wmax - rd.slack_bound(s, S) > need:
            return False, "FAIL"
    return True, "rainbow-slack"


# ------------------------------------------------------------- enumeration
def _exists_indep(adj, s, k):
    if k <= 0:
        return True

    def rec(cands, chosen):
        if chosen == k:
            return True
        if chosen + bin(cands).count("1") < k:
            return False
        v = (cands & -cands).bit_length() - 1
        if rec(cands & ~((1 << v) | adj[v]), chosen + 1):
            return True
        return rec(cands & ~(1 << v), chosen)

    return rec((1 << s) - 1, 0)


def _alpha_ok(adj, s, target):
    if target is None:
        return True
    if isinstance(target, tuple):
        lo, hi = target
        return ((lo == 0 or _exists_indep(adj, s, lo))
                and not _exists_indep(adj, s, hi + 1))
    return (_exists_indep(adj, s, target)
            and not _exists_indep(adj, s, target + 1))


def gen_models_sorted(s, ell, e_targets, alpha_target,
                      ext_edgeless=False, ext_star=False):
    """Like pricing45.gen_models, but exterior neighbourhood
    assignments are generated only in nondecreasing order.  Every
    orbit under exterior permutations has such a representative, so
    orbit enumeration and no-model checks are unaffected."""
    k = s - ell
    opts = p.cycle_assign_opts(ell)
    assign_by_total = defaultdict(list)
    for tup in itertools.combinations_with_replacement(opts, k):
        assign_by_total[sum(p.w(m) for m in tup)].append(tup)
    chord_subsets = defaultdict(list)
    chords_all = p.chord_list(ell)
    for r in range(len(chords_all) + 1):
        for comb in itertools.combinations(chords_all, r):
            if p.chords_ok(ell, comb):
                chord_subsets[r].append(comb)
    cyc = [tuple(sorted((i, (i + 1) % ell))) for i in range(ell)]
    pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
    for e in e_targets:
        extra = e - ell
        for nc, clist in chord_subsets.items():
            if nc > extra:
                continue
            for ncr, alist in assign_by_total.items():
                ne = extra - nc - ncr
                if ne < 0 or ne > len(pairs):
                    continue
                if ext_edgeless and ne != 0:
                    continue
                for chords in clist:
                    chord_masks = [(1 << a) | (1 << b) for a, b in chords]
                    for assign in alist:
                        if any(cm & am == cm
                               for cm in chord_masks for am in assign):
                            continue
                        compat = [(i, j) for i, j in pairs
                                  if not assign[i] & assign[j]]
                        if len(compat) < ne:
                            continue
                        for ee in itertools.combinations(compat, ne):
                            if ne >= 3 and any(
                                    all(q in ee for q in
                                        [(a, b), (a, c), (b, c)])
                                    for a, b, c in
                                    itertools.combinations(range(k), 3)):
                                continue
                            if ext_star and ee and not any(
                                    all(c in ed for ed in ee)
                                    for c in range(k)):
                                continue
                            E = list(cyc) + list(chords)
                            for t, am in enumerate(assign):
                                for v in range(ell):
                                    if am >> v & 1:
                                        E.append((v, ell + t))
                            E += [(ell + i, ell + j) for i, j in ee]
                            if alpha_target is not None:
                                adj = [0] * s
                                for a, b in E:
                                    adj[a] |= 1 << b
                                    adj[b] |= 1 << a
                                if not _alpha_ok(adj, s, alpha_target):
                                    continue
                            yield e, E


def orbit_reps(s, ell, es, alpha, edgeless, star):
    """Orbit representatives under dihedral x exterior permutations,
    with a batched canonical form (min permuted edge-mask integer)."""
    G = p.dihedral_ext_group(ell, s)
    edges = [(i, j) for i in range(s) for j in range(i + 1, s)]
    eidx = {e: k for k, e in enumerate(edges)}
    W = np.zeros((len(G), len(edges)), dtype=np.uint64)
    for gi, perm in enumerate(G):
        for k, (a, b) in enumerate(edges):
            x, y = perm[a], perm[b]
            if x > y:
                x, y = y, x
            W[gi, k] = np.uint64(1) << np.uint64(eidx[(x, y)])
    reps, cnt = {}, Counter()
    batch = []

    def flush(batch):
        if not batch:
            return
        bits = np.zeros((len(batch), len(edges)), dtype=np.uint64)
        for i, (e, E) in enumerate(batch):
            for a, b in E:
                if a > b:
                    a, b = b, a
                bits[i, eidx[(a, b)]] = 1
        keys = (bits @ W.T).min(axis=1)
        for (e, E), key in zip(batch, keys):
            reps.setdefault((e, int(key)), E)

    for e, E in gen_models_sorted(s, ell, es, alpha, edgeless, star):
        cnt[e] += 1
        batch.append((e, E))
        if len(batch) >= 2000:
            flush(batch)
            batch = []
    flush(batch)
    return reps, cnt


GENERIC_CHECKS = p44.GENERIC_CHECKS

# (name, s, ell, e list, alpha, ext_edgeless, ext_star, allowance)
PRICING_CASES = [
    ("s8 l5", 8, 5, [8, 9, 10, 11, 12, 13], None, False, False, 40),
    ("s8 l7", 8, 7, [11, 12, 13], None, False, False, 40),
    ("s9 l5 a<=4", 9, 5, [16, 17], (0, 4), False, False, 57),
    ("s9 l7 a<=4", 9, 7, [16, 17], (0, 4), False, False, 57),
    ("s9 l9 a<=4", 9, 9, [16, 17], (0, 4), False, False, 57),
    ("s9 l5 a5", 9, 5, [12, 13, 14, 15, 16], 5, False, False, 57),
    ("s9 l7 a5", 9, 7, [12, 13, 14, 15, 16], 5, False, False, 57),
    ("s9 l5 a6", 9, 5, [11, 12, 13], 6, True, False, 57),
    ("s10 l5 a<=4", 10, 5, [20], (0, 4), False, False, 73),
    ("s10 l7 a<=4", 10, 7, [20], (0, 4), False, False, 73),
    ("s10 l9 a<=4", 10, 9, [20], (0, 4), False, False, 73),
    ("s10 l9 a5", 10, 9, [19, 20, 21], 5, False, False, 73),
    ("s10 l7 a5", 10, 7, [16, 17, 18, 19, 20, 21], 5, False, False, 73),
    ("s10 l5 a5", 10, 5, [16, 17, 18, 19, 20, 21], 5, False, False, 73),
    ("s10 l7 a6", 10, 7, [15, 16, 17, 18, 19], 6, True, False, 73),
    ("s10 l5 a7", 10, 5, [11, 12, 13, 14, 15], 7, True, False, 73),
]
NONE_CASES = [  # (name, s, ell, e list, alpha, ext_edgeless, ext_star)
    ("s8 l5 e14", 8, 5, [14], None, False, False),
    ("s8 l7 e14", 8, 7, [14], None, False, False),
    ("s9 l7 e18-19", 9, 7, [18, 19], None, False, False),
    ("s9 l9 e18-19", 9, 9, [18, 19], None, False, False),
    ("s9 l5 a5 e17", 9, 5, [17], 5, False, False),
    ("s9 l7 a5 e17", 9, 7, [17], 5, False, False),
    ("s10 l5 a<=4 e21", 10, 5, [21], (0, 4), False, False),
    ("s10 l7 a<=4 e21", 10, 7, [21], (0, 4), False, False),
    ("s10 l9 a<=4 e21", 10, 9, [21], (0, 4), False, False),
    ("s10 l7 e22", 10, 7, [22], None, False, False),
    ("s10 l9 e22", 10, 9, [22], None, False, False),
    ("s10 l5 a6 e20-21", 10, 5, [20, 21], 6, False, True),
    ("s10 l7 a6 e20-21", 10, 7, [20, 21], 6, True, False),
]


def _work(task):
    name, s, e, E, allow = task
    ok, outcome = model_check(s, E, allow - e)
    return name, e, ok, outcome, E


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
                      gen_models_sorted(s, ell, es, alpha, edgeless, star))
        print(f"  {name}: generated {dict(sorted(cnt.items())) or 'none'}",
              flush=True)
        allok = allok and not cnt

    tasks = []
    for name, s, ell, es, alpha, edgeless, star, allow in PRICING_CASES:
        reps, cnt = orbit_reps(s, ell, es, alpha, edgeless, star)
        print(f"{name}: generated {dict(sorted(cnt.items()))}, orbits "
              f"{dict(sorted(Counter(e for e, _ in reps).items()))}",
              flush=True)
        tasks += [(name, s, e, E, allow) for (e, _), E in reps.items()]
    print(f"total orbit models to check: {len(tasks)}", flush=True)

    results = defaultdict(list)
    if args.jobs > 1:
        with Pool(args.jobs) as pool:
            for r in pool.imap_unordered(_work, tasks, chunksize=4):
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
            outcomes = Counter(r[3] for r in rs)
            extra = ", ".join(f"{k}={v}" for k, v in sorted(outcomes.items())
                              if k != "priced")
            print(f"{name} e={e}: orbits={len(rs)}"
                  f"{f' ({extra})' if extra else ''} "
                  f"surplus<={allow - e}, e+surplus<={allow} "
                  f"{'OK' if ok else 'FAIL'}")
    print(f"{'ALL OK: n=42 closed (s=8,9,10 within allowance)' if allok else 'SOME CHECKS FAILED'}"
          f"  [{time.time() - t_start:.0f}s]")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
