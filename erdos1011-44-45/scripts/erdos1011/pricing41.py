#!/usr/bin/env python3
"""n=41 joint certificates for Erdos #1011 residual cases s=8,9,10.

Conclusion checked by this script: e(R) + surplus <= allowance(41,s)
for s=8 (39), s=9 (55), s=10 (71).  Together with the Agrawal/Kitamura
reduction (s<=6 and s>=12 excluded for every n, s=7 bound 21 <= 22,
s=11 degree-average excluded at n=41 since 41*30=1230 < 4*312) this
gives M_5(41) <= floor(35^2/4)+5 = 311 at the level of a computation
certificate, matching the blow-up construction with 311 edges.
Lean formalisation and novelty re-check are NOT done here.

Method: pricing42.py (coverage+slack+parity+rainbow) with the priced
model ranges extended one/two edge levels down, plus two strengthenings:

1. Exact rainbow cover.  pricing42's slack_bound only distinguished
   |F| <= 1, = 2, >= 3 for the non-tight family F and returned 1 when
   there were no critical colourings.  RainbowData.min_F computes the
   exact minimum |F| (covering full\\S and rainbow-covering all
   critical colourings) by branch and bound.  This closes e.g. the
   s=8, ell=5, e=9 models, where min |F| = 5 (pricing42 gave 3).
   With this, s=9 and s=10 close completely, and in s=8 only
   14 orbit models remain, each failing by exactly one:
   ell=5, e=7 (2 models) and e=11 (ell=5: 8, ell=7: 4).

2. Structured MILP for the remaining s=8 models.  For such a model
   pricing+rainbow gives surplus <= need+1 (need = 39-e), so a
   counterexample needs surplus = need+1.  Then the tight union S
   must attain the bound: weight(P) = floor(max_J value(U,S,J)/2) =: W,
   slack(P,B) = min|F| in {0,1}, and surplus = weight(P)-slack.
   Hence F is empty (S full) or a single J0 with hits_P(J0)=|J0|+1
   covering full\\S and rainbow-covering the critical colourings,
   every other B member is tight and contained in S, P is minimal
   dominating, and every I in A\\P has DegreeCompatible equality
   cross_B(I)=|I|.  Also only the balanced split a+b=33,
   (a,b)=(16,17) or (17,16), can be a counterexample: otherwise
   ab <= 270 and e(H) <= 270+e+(need+1) = 310 <= 311.  The balanced
   caps are |A|<=15, |B|<=16 resp. |A|<=16, |B|<=15.
   structured_infeasible() encodes all of this (DegreeCompatible,
   coverage and rainbow on both sides, caps, the equality structure
   above) as a MILP for each attaining S, each candidate J0 and each
   balanced cap pair, and HiGHS (scipy.optimize.milp) proves every
   case infeasible.  Cap prices in the pricing dual give no gain on
   these models (lambda=0 LP-optimal, checked separately), and the
   plain exact-surplus MILP does not prove the e=7 models in 120s
   (dual bound 52-55 with the y-DC cuts, incumbent 14-17); the
   equality structure from pricing is what makes it tractable.

Coverage of cases (generic refined bounds are pricing44's, rechecked
here; models are orbit representatives as in pricing42.py, priced
ranges extended down to where the generic bound takes over):
  s=8 (allow 39): ell=5 generic q=33, e<=6; models e=7..13.
    ell=7 generic q=30, e<=9; models e=10..13.  e=14 no models.
  s=9 (allow 55): alpha<=4 generic q=42, e<=13; models e=14..17.
    alpha=5 generic q=46, e<=9; models e=10..16 (ell=5,7).
    alpha=6 (ell=5, exterior edgeless) universe q=47, e<=8;
    models e=9..13.
  s=10 (allow 71): alpha<=4 generic q=54, e<=17; models e=18..20.
    alpha=5: ell=9 universe q=55, e<=16, models e=17..21;
    ell=5,7 generic q=58, e<=13, models e=14..21.
    alpha=6: ell=5 exterior star universe q=54, e<=17, models
    e=18,19; ell=7 exterior edgeless universe q=59, e<=12,
    models e=13..19.  alpha=7 universe q=63, e<=8; models e=9..15.

Implementation: bad pricing rows of a model are filtered through the
bad rows of its branch universe (row value is monotone in the
universe), which speeds the model checks up by an order of magnitude
over pricing42.py's per-model row enumeration.  Runtime about
12 minutes on 4 cores (python3 pricing41.py [--jobs N]), of which
the structured MILP stage is about 90 seconds; 31,936 orbit models.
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


    def min_F(self, s, S, cap=8):
        """Exact minimum size of a non-tight family F (members not
        contained in S) covering full\\S and rainbow-covering all
        critical colourings; capped at cap+1.  slack >= |F|.
        This strengthens slack_bound, which only distinguished
        |F| <= 1, = 2, >= 3 and returned 1 when crit was empty."""
        full = (1 << s) - 1
        T = full & ~S
        crit = self.critical_mask(S)
        cands = []
        for J in self.U:
            if J & ~S == 0:
                continue
            m = self.mask[J] & crit
            t = J & T
            if m or t:
                cands.append((J, m, t))
        kept = []
        for J, m, t in sorted(cands, key=lambda x: -(bin(x[1]).count("1")
                                                     + bin(x[2]).count("1"))):
            if any((m | km) == km and (t | kt) == kt for _, km, kt in kept):
                continue
            kept.append((J, m, t))
        cands = kept

        def can(crit, T, k):
            if crit == 0 and T == 0:
                return True
            if k == 0:
                return False
            best = None
            tt = T
            while tt:
                v = (tt & -tt).bit_length() - 1
                tt &= tt - 1
                cov = [c for c in cands if c[2] >> v & 1]
                if not cov:
                    return False
                if best is None or len(cov) < len(best):
                    best = cov
            if crit:
                b = (crit & -crit).bit_length() - 1
                cov = [c for c in cands if c[1] >> b & 1]
                if not cov:
                    return False
                if best is None or len(cov) < len(best):
                    best = cov
            for J, m, t in sorted(best, key=lambda c: -bin(c[1] & crit).count("1")):
                if can(crit & ~m, T & ~t, k - 1):
                    return True
            return False

        for k in range(cap + 1):
            if can(crit, T, k):
                return k
        return cap + 1


def fast_bad_rows(s, U, need, univ_bad):
    """Bad rows of model universe U, filtered through the bad rows of
    a branch universe U_univ >= U: a row not bad for U_univ is not bad
    for U (row value is monotone in the universe, excess >= 0), and
    for a universe-bad row the universe-optimal price gives an upper
    bound on the model row value; only rows still exceeding the
    threshold get the exact integer-price fallback."""
    full = (1 << s) - 1
    Uset = set(U)
    rows = [r for r in univ_bad if r[1] in Uset]
    if not rows:
        return []
    S = np.array([r[0] for r in rows], dtype=np.int64)
    J = np.array([r[1] for r in rows], dtype=np.int64)
    a = np.array([r[3][0] for r in rows], dtype=np.int64)
    b = np.array([r[3][1] for r in rows], dtype=np.int64)
    Uarr = np.array(U, dtype=np.int64)
    sizes = np.array([p.w(m) for m in U], dtype=np.int64)
    O = S & ~J
    u = p.POPCOUNT[O[:, None] & Uarr[None, :]]
    v = ((J[:, None] & Uarr[None, :]) != 0).astype(np.int64)
    exc = np.maximum(0, 2 * sizes[None, :] - a[:, None] * u - b[:, None] * v)
    exc = np.where((u == 0) & (v == 0), 0, exc)
    vals = p.POPCOUNT[J] * (b + a * p.POPCOUNT[O]) + exc.sum(1)
    thresh = np.where(S == full, 2 * need + 1, 2 * need + 3)
    bad = []
    for i in np.where(vals > thresh)[0]:
        val, ab = p.row_min_int(U, int(S[i]), int(J[i]))
        if val > thresh[i]:
            bad.append((int(S[i]), int(J[i]), val, ab))
    return bad


UNIVERSES = {
    "s8 l5": lambda: p44.cycle_universe(8, 5),
    "s8 l7": lambda: p44.cycle_universe(8, 7),
    "s9 l5 a<=4": lambda: p44.alpha_universe(9, 4),
    "s9 l7 a<=4": lambda: p44.alpha_universe(9, 4),
    "s9 l9 a<=4": lambda: p44.alpha_universe(9, 4),
    "s9 l5 a5": lambda: p44.alpha_universe(9, 5),
    "s9 l7 a5": lambda: p44.alpha_universe(9, 5),
    "s9 l5 a6": lambda: p44.cycle_universe(9, 5),
    "s10 l5 a<=4": lambda: p44.alpha_universe(10, 4),
    "s10 l7 a<=4": lambda: p44.alpha_universe(10, 4),
    "s10 l9 a<=4": lambda: p44.alpha_universe(10, 4),
    "s10 l9 a5": lambda: p44.cycle_universe(10, 9, alpha_cap=5),
    "s10 l7 a5": lambda: p44.alpha_universe(10, 5),
    "s10 l5 a5": lambda: p44.alpha_universe(10, 5),
    "s10 l5 a6star": lambda: p44.cycle_universe(10, 5, [(9, i) for i in range(5, 9)]),
    "s10 l7 a6": lambda: p44.cycle_universe(10, 7),
    "s10 l5 a7": lambda: p44.cycle_universe(10, 5),
}


def model_check(s, E, need, univ_bad=None):
    """Certify surplus <= need for residual model E.
    Returns (ok, outcome) with outcome in
    {'priced', 'rainbow-excluded', 'rainbow-slack', 'FAIL'}."""
    U = p.indep(s, E)
    full = (1 << s) - 1
    bad = (fast_bad_rows(s, U, need, univ_bad) if univ_bad is not None
           else bad_rows(s, U, need)[0])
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
        if wmax - rd.min_F(s, S) > need:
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



def structured_infeasible(s, E, need, S, W, J0, capA, capB, tl=60):
    """MILP feasibility of surplus = need+1 with tight union S,
    weight(P) = W and non-tight family F = {J0} (J0=None: F empty),
    under DegreeCompatible, coverage and rainbow on both sides and
    the family-size caps.  Returns True iff HiGHS proves infeasible.
    See the module docstring for why a counterexample must have
    exactly this form."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    U = p.indep(s, E)
    m = len(U)
    idx = {I: k for k, I in enumerate(U)}
    pairs = [(i, j) for i in range(m) for j in range(m) if U[i] & U[j]]
    P = len(pairs)
    pidx = {pr: k for k, pr in enumerate(pairs)}
    # vars: x = A indicators, z = B indicators, pp = P indicators,
    # y = crossing indicators for pairs (I in A, J in B)
    N = 3 * m + P
    rows, lo, hi = [], [], []

    def add(c, l, u):
        rows.append(c); lo.append(l); hi.append(u)

    inter = [[j for j in range(m) if U[i] & U[j]] for i in range(m)]
    for i in range(m):  # DegreeCompatible, both directions
        add({i: p.w(U[i]), **{m + j: -1 for j in inter[i]}}, -np.inf, 0)
        add({m + i: p.w(U[i]), **{j: -1 for j in inter[i]}}, -np.inf, 0)
    add({i: 1 for i in range(m)}, -np.inf, capA)
    add({m + i: 1 for i in range(m)}, -np.inf, capB)
    for v in range(s):  # coverage, both sides
        add({i: 1 for i in range(m) if U[i] >> v & 1}, 1, np.inf)
        add({m + i: 1 for i in range(m) if U[i] >> v & 1}, 1, np.inf)
    for col in proper_colourings(s, E):  # rainbow, both sides
        rain = [i for i in range(m)
                if len({col[v] for v in range(s) if U[i] >> v & 1}) == 3]
        add({i: 1 for i in rain}, 1, np.inf)
        add({m + i: 1 for i in rain}, 1, np.inf)
    for k, (i, j) in enumerate(pairs):
        add({3 * m + k: 1, i: -1}, -np.inf, 0)
        add({3 * m + k: 1, m + j: -1}, -np.inf, 0)
        add({3 * m + k: 1, i: -1, m + j: -1}, -1, np.inf)
    for i in range(m):  # y-form DegreeCompatible cuts
        add({**{3 * m + pidx[(i, j)]: 1 for j in inter[i]},
             i: -p.w(U[i])}, 0, np.inf)
        add({**{3 * m + pidx[(j, i)]: 1 for j in inter[i]},
             m + i: -p.w(U[i])}, 0, np.inf)
    for i in range(m):  # P subseteq A
        add({2 * m + i: 1, i: -1}, -np.inf, 0)
    add({2 * m + i: p.w(U[i]) for i in range(m)}, W, W)
    add({**{i: p.w(U[i]) for i in range(m)},
         **{m + i: p.w(U[i]) for i in range(m)},
         **{3 * m + k: -1 for k in range(P)}}, need + 1, need + 1)
    j0 = idx[J0] if J0 is not None else None
    M = m
    for j in range(m):
        hits = {2 * m + i: 1 for i in inter[j]}
        add({**hits, m + j: -p.w(U[j])}, 0, np.inf)  # hits >= |J| if J in B
        if j == j0:
            add({m + j: 1}, 1, 1)
            add(hits, p.w(U[j]) + 1, p.w(U[j]) + 1)
        elif U[j] & ~S:
            add({m + j: 1}, 0, 0)  # other B members are tight, hence in S
        else:
            add({**hits, m + j: M}, -np.inf, p.w(U[j]) + M)  # tight if in B
    for v in range(s):  # union of tight members = S
        if S >> v & 1:
            add({m + j: 1 for j in range(m)
                 if U[j] & ~S == 0 and U[j] >> v & 1}, 1, np.inf)
    for i in range(m):  # A\\P DegreeCompatible equality
        add({**{3 * m + pidx[(i, j)]: 1 for j in inter[i]},
             i: -p.w(U[i]), 2 * m + i: -M}, -np.inf, 0)
    for i in range(m):  # P minimal: each member crosses a tight B member
        add({**{m + j: 1 for j in inter[i] if U[j] & ~S == 0},
             2 * m + i: -1}, 0, np.inf)
    A = lil_matrix((len(rows), N), dtype=float)
    for i, c in enumerate(rows):
        for k, v in c.items():
            A[i, k] = v
    res = milp(np.zeros(N), integrality=np.ones(N),
               bounds=Bounds(np.zeros(N), np.ones(N)),
               constraints=LinearConstraint(A.tocsr(), lo, hi),
               options={'time_limit': tl, 'mip_rel_gap': 0})
    return res.status == 2  # infeasible


def structured_check(s, E, need):
    """Close a model that pricing+rainbow leaves at surplus <= need+1
    by the structured MILP over all attaining tight unions S,
    candidate non-tight members J0 and balanced cap pairs.
    Only s=8 (a+b=33, balanced caps (15,16)/(16,15)) is supported."""
    assert s == 8
    U = p.indep(s, E)
    bad, _ = bad_rows(s, U, need)
    byS = defaultdict(int)
    for S, J, val, ab in bad:
        byS[S] = max(byS[S], val)
    rd = RainbowData(s, E, U)
    full = (1 << s) - 1
    cases = 0
    for S, val in sorted(byS.items()):
        W = val // 2
        minF = rd.min_F(s, S) if S != full else 0
        if W - minF <= need:
            continue
        if W - minF != need + 1 or minF > 1:
            return False, cases
        T = full & ~S
        crit = rd.critical_mask(S) if S != full else 0
        if minF == 0:
            cands = [None]
        else:
            cands = [J for J in U if J & ~S and (J & T) == T
                     and (rd.mask[J] & crit) == crit]
        for capA, capB in [(15, 16), (16, 15)]:
            for J0 in cands:
                cases += 1
                if not structured_infeasible(s, E, need, S, W, J0,
                                             capA, capB):
                    return False, cases
    return True, cases


GENERIC_CHECKS = p44.GENERIC_CHECKS

# (name, s, ell, e list, alpha, ext_edgeless, ext_star, allowance)
PRICING_CASES = [
    ("s8 l5", 8, 5, [7, 8, 9, 10, 11, 12, 13], None, False, False, 39),
    ("s8 l7", 8, 7, [10, 11, 12, 13], None, False, False, 39),
    ("s9 l5 a<=4", 9, 5, [14, 15, 16, 17], (0, 4), False, False, 55),
    ("s9 l7 a<=4", 9, 7, [14, 15, 16, 17], (0, 4), False, False, 55),
    ("s9 l9 a<=4", 9, 9, [14, 15, 16, 17], (0, 4), False, False, 55),
    ("s9 l5 a5", 9, 5, [10, 11, 12, 13, 14, 15, 16], 5, False, False, 55),
    ("s9 l7 a5", 9, 7, [10, 11, 12, 13, 14, 15, 16], 5, False, False, 55),
    ("s9 l5 a6", 9, 5, [9, 10, 11, 12, 13], 6, True, False, 55),
    ("s10 l5 a<=4", 10, 5, [18, 19, 20], (0, 4), False, False, 71),
    ("s10 l7 a<=4", 10, 7, [18, 19, 20], (0, 4), False, False, 71),
    ("s10 l9 a<=4", 10, 9, [18, 19, 20], (0, 4), False, False, 71),
    ("s10 l9 a5", 10, 9, [17, 18, 19, 20, 21], 5, False, False, 71),
    ("s10 l7 a5", 10, 7, [14, 15, 16, 17, 18, 19, 20, 21], 5, False, False, 71),
    ("s10 l5 a5", 10, 5, [14, 15, 16, 17, 18, 19, 20, 21], 5, False, False, 71),
    ("s10 l5 a6star", 10, 5, [18, 19], 6, False, True, 71),
    ("s10 l7 a6", 10, 7, [13, 14, 15, 16, 17, 18, 19], 6, True, False, 71),
    ("s10 l5 a7", 10, 5, [9, 10, 11, 12, 13, 14, 15], 7, True, False, 71),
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
    name, s, e, E, allow, univ_bad = task
    ok, outcome = model_check(s, E, allow - e, univ_bad)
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
        univ = UNIVERSES[name]()
        univ_bad = {e: bad_rows(s, univ, allow - e)[0] for e in es}
        print(f"{name}: universe bad rows "
              f"{ {e: len(univ_bad[e]) for e in es} }", flush=True)
        tasks += [(name, s, e, E, allow, univ_bad[e])
                  for (e, _), E in reps.items()]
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

    # structured MILP stage for models pricing+rainbow leaves open
    for (name, e), rs in sorted(results.items()):
        for r in rs:
            if not r[2]:
                s = dict((c[0], c[1]) for c in PRICING_CASES)[name]
                allow = dict((c[0], c[7]) for c in PRICING_CASES)[name]
                ok, cases = structured_check(s, r[4], allow - e)
                print(f"structured {name} e={e}: {cases} MILP cases "
                      f"{'all infeasible' if ok else 'NOT closed'}",
                      flush=True)
                if ok:
                    r = (r[0], r[1], True, 'structured-milp', r[4])
                    rs[rs.index(next(x for x in rs
                                     if x[4] == r[4] and not x[2]))] = r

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
    print(f"{'ALL OK: n=41 closed (s=8,9,10 within allowance)' if allok else 'SOME CHECKS FAILED'}"
          f"  [{time.time() - t_start:.0f}s]")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
