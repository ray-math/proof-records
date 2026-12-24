#!/usr/bin/env python3
"""n=40 joint certificates for Erdos #1011 residual cases s=8,9,10.

Goal: M_5(40) <= floor(34^2/4)+5 = 294, matching the blow-up
construction with 294 edges.  Allowances A(40,s) = 294-floor((40-s)^2/4):
s=7: 22 (existing bound 21), s=8: 38, s=9: 54, s=10: 69, and s=11 is
excluded by degree average (40*29 = 1160 < 4*295 = 1180); s<=6 and
s>=12 are excluded for every n by the Agrawal/Kitamura reduction.
So it suffices to certify e(R) + surplus <= A(40,s) for s=8,9,10.
Lean formalisation and novelty re-check are NOT done here.

Method: pricing41.py (coverage+slack+parity+exact rainbow cover+
structured MILP) extended one step down.  Model ranges are extended
to where the generic refined bounds (pricing44) take over:
  s=8 (allow 38): ell=5 generic q=33, e<=5, models e=6..13;
    ell=7 generic q=30, e<=8, models e=9..13.  e=14 no models.
  s=9 (allow 54): alpha<=4 generic q=42, e<=12, models e=13..17;
    alpha=5 generic q=46, e<=8, models e=9..16 (ell=5,7);
    alpha=6 (ell=5, exterior edgeless) universe q=47, e<=7,
    models e=8..13.
  s=10 (allow 69): alpha<=4 generic q=54, e<=15, models e=16..20;
    alpha=5: ell=9 universe q=55, e<=14, models e=15..21;
    ell=5,7 generic q=58, e<=11, models e=12..21;
    alpha=6: ell=5 exterior star universe q=54, e<=15, models
    e=16..19; ell=7 exterior edgeless universe q=59, e<=10, models
    e=11..19.  alpha=7 universe q=63, e<=6, models e=7..15.

Pricing+rainbow (exact min|F|) leaves some orbit models with bound
need+1 or need+2 (need = allowance-e).  Those are closed by a
generalised structured MILP.  A counterexample has surplus
t in {need+1, ..., bound} and ab+e+t >= 295 for its split a+b=40-s
(ab = floor((40-s)^2/4) is maximal, so only near-balanced splits
survive, with caps |A|<=a-1, |B|<=b-1).  For its tight union S
(a bad pricing row set with W_S = floor(max_J value(U,S,J)/2) and
minF(S) = exact rainbow-cover minimum), weight(P)=W' for some
t+minF(S) <= W' <= W_S and slack(P,B) = W'-t.  Writing
F' = {J in B : J not contained in S} (these cover full\\S and
rainbow-cover the critical colourings, each contributing excess
hits_P(J)-|J| >= 1 to slack), the cases are enumerated over
(S, t, W', caps, F', excess pattern of F'); the remaining excess
r = slack - sum(excess of F') is distributed among B members
contained in S (tight constraints if r=0, excess variables if r>0;
in practice slack <= 2).  Each case is a MILP encoding
DegreeCompatible, coverage and rainbow on both sides, caps, the
equality structure above, A\\P DegreeCompatible equality and
P minimality (crosses a B member contained in S; tight when r=0).
HiGHS (scipy.optimize.milp) must prove every case infeasible.
F' cases are reduced to orbit representatives under the stabiliser
of (E,S) in the dihedral x exterior-permutation group; when F'
enumeration would give >40 cases for one (S,t,W') (sparse models,
slack=2), a single general MILP with non-tight/excess variables
replaces the enumeration.  Neither encoding uses crossing
variables: surplus=t follows from weight(P)=W', slack=W'-t and
A\\P equality via surplus = weight(P)-slack
+ sum_{I in A\\P} (|I|-cross_B(I)).

Implementation notes: universe bad rows are passed to workers once
(initializer), exact row values for candidate-bad rows are computed
by vectorised candidate prices with row_min_int fallback, rainbow
colourings are canonicalised up to colour permutation, and rainbow
MILP constraints use inclusion-minimal rainbow families.
"""
import argparse
import itertools
import os
import sys
import time
from collections import Counter, defaultdict
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pricing41 as p41
import pricing45 as p
import pricing44 as p44
import numpy as np

ALLOW = {8: 38, 9: 54, 10: 69}
TARGET = 295  # counterexample needs ab + e + surplus >= 295

# (name, s, ell, e list, alpha, ext_edgeless, ext_star, allowance)
PRICING_CASES = [
    ("s8 l5", 8, 5, [6, 7, 8, 9, 10, 11, 12, 13], None, False, False, 38),
    ("s8 l7", 8, 7, [9, 10, 11, 12, 13], None, False, False, 38),
    ("s9 l5 a<=4", 9, 5, [13, 14, 15, 16, 17], (0, 4), False, False, 54),
    ("s9 l7 a<=4", 9, 7, [13, 14, 15, 16, 17], (0, 4), False, False, 54),
    ("s9 l9 a<=4", 9, 9, [13, 14, 15, 16, 17], (0, 4), False, False, 54),
    ("s9 l5 a5", 9, 5, [9, 10, 11, 12, 13, 14, 15, 16], 5, False, False, 54),
    ("s9 l7 a5", 9, 7, [9, 10, 11, 12, 13, 14, 15, 16], 5, False, False, 54),
    ("s9 l5 a6", 9, 5, [8, 9, 10, 11, 12, 13], 6, True, False, 54),
    ("s10 l5 a<=4", 10, 5, [16, 17, 18, 19, 20], (0, 4), False, False, 69),
    ("s10 l7 a<=4", 10, 7, [16, 17, 18, 19, 20], (0, 4), False, False, 69),
    ("s10 l9 a<=4", 10, 9, [16, 17, 18, 19, 20], (0, 4), False, False, 69),
    ("s10 l9 a5", 10, 9, [15, 16, 17, 18, 19, 20, 21], 5, False, False, 69),
    ("s10 l7 a5", 10, 7, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
     5, False, False, 69),
    ("s10 l5 a5", 10, 5, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
     5, False, False, 69),
    ("s10 l5 a6star", 10, 5, [16, 17, 18, 19], 6, False, True, 69),
    ("s10 l7 a6", 10, 7, [11, 12, 13, 14, 15, 16, 17, 18, 19],
     6, True, False, 69),
    ("s10 l5 a7", 10, 5, [7, 8, 9, 10, 11, 12, 13, 14, 15],
     7, True, False, 69),
]
NONE_CASES = p41.NONE_CASES
GENERIC_CHECKS = p44.GENERIC_CHECKS


# ---------------------------------------------------------- rainbow data
class FastRainbow(p41.RainbowData):
    """RainbowData with colourings canonicalised up to colour
    permutation (rainbow property is permutation-invariant)."""

    def __init__(self, s, E, U):
        cols = set()
        for col in p41.proper_colourings(s, E):
            mp, nxt, can = {}, 0, []
            for c in col:
                if c not in mp:
                    mp[c] = nxt
                    nxt += 1
                can.append(mp[c])
            cols.add(tuple(can))
        cols = sorted(cols)
        self.n = len(cols)
        self.U = U
        self.mask = {}
        if not cols:
            return
        cmasks = np.zeros((len(cols), 3), dtype=np.int64)
        for k, col in enumerate(cols):
            for v, c in enumerate(col):
                cmasks[k, c] |= 1 << v
        Uarr = np.array(U, dtype=np.int64)
        rain = ((Uarr[None, :] & cmasks[:, 0][:, None]) != 0) & \
               ((Uarr[None, :] & cmasks[:, 1][:, None]) != 0) & \
               ((Uarr[None, :] & cmasks[:, 2][:, None]) != 0)
        for i, I in enumerate(U):
            self.mask[I] = int.from_bytes(
                np.packbits(rain[:, i]).tobytes(), "big")
        self.allbits = int.from_bytes(
            np.packbits(np.ones(self.n, dtype=bool)).tobytes(), "big")


def rainbow_families(s, E, U):
    """Inclusion-minimal rainbow-index bitmasks over U, one per
    distinct rainbow family of a proper 3-colouring."""
    cols = p41.proper_colourings(s, E)
    Uarr = np.array(U, dtype=np.int64)
    fams = set()
    for col in cols:
        cmasks = [0, 0, 0]
        for v, c in enumerate(col):
            cmasks[c] |= 1 << v
        rain = ((Uarr & cmasks[0]) != 0) & ((Uarr & cmasks[1]) != 0) \
            & ((Uarr & cmasks[2]) != 0)
        mask = 0
        for i in np.where(rain)[0]:
            mask |= 1 << int(i)
        fams.add(mask)
    kept = []
    for m in sorted(fams, key=lambda m: bin(m).count("1")):
        if any(m | k == m for k in kept):
            continue
        kept.append(m)
    return kept


# ------------------------------------------------------------ fast pricing
def univ_arrays(bad):
    if not bad:
        z = np.zeros(0, dtype=np.int64)
        return z, z, z, z
    return (np.array([r[0] for r in bad], dtype=np.int64),
            np.array([r[1] for r in bad], dtype=np.int64),
            np.array([r[3][0] for r in bad], dtype=np.int64),
            np.array([r[3][1] for r in bad], dtype=np.int64))


def fast_bad_rows2(s, U, need, univ):
    """Bad rows (S,J,exact value,prices) of model universe U, filtered
    through branch-universe bad rows (arrays from univ_arrays)."""
    Sarr, Jarr, aarr, barr = univ
    if len(Sarr) == 0:
        return []
    inU = np.zeros(1 << s, dtype=bool)
    inU[np.array(U, dtype=np.int64)] = True
    sel = np.where(inU[Jarr])[0]
    if len(sel) == 0:
        return []
    S, J, a, b = Sarr[sel], Jarr[sel], aarr[sel], barr[sel]
    Uarr = np.array(U, dtype=np.int64)
    sizes = np.array([p.w(m) for m in U], dtype=np.int64)
    O = S & ~J
    u = p.POPCOUNT[O[:, None] & Uarr[None, :]]
    v = ((J[:, None] & Uarr[None, :]) != 0).astype(np.int64)
    exc = np.maximum(0, 2 * sizes[None, :] - a[:, None] * u
                     - b[:, None] * v)
    exc = np.where((u == 0) & (v == 0), 0, exc)
    vals = p.POPCOUNT[J] * (b + a * p.POPCOUNT[O]) + exc.sum(1)
    full = (1 << s) - 1
    thresh = np.where(S == full, 2 * need + 1, 2 * need + 3)
    cand_idx = np.where(vals > thresh)[0]
    if len(cand_idx) == 0:
        return []
    # exact-ish: vectorised candidate prices, fallback row_min_int
    alpha = int(sizes.max())
    cand = p.candidate_prices(s, alpha)
    Sc, Jc, Oc = S[cand_idx], J[cand_idx], O[cand_idx]
    r = p.POPCOUNT[Sc]
    jj = p.POPCOUNT[Jc]
    nclass = (alpha + 1) * 2 * (alpha + 1)
    hist = np.zeros((len(cand_idx), nclass), dtype=np.int64)
    chunk = 2000
    for st in range(0, len(cand_idx), chunk):
        en = min(len(cand_idx), st + chunk)
        uu = p.POPCOUNT[Oc[st:en, None] & Uarr[None, :]]
        vv = ((Jc[st:en, None] & Uarr[None, :]) != 0).astype(np.int64)
        cls = (uu * 2 + vv) * (alpha + 1) + sizes[None, :]
        idx = (np.arange(en - st)[:, None] * nclass + cls).ravel()
        hist[st:en] = np.bincount(
            idx, minlength=(en - st) * nclass).reshape(en - st, nclass)
    classes = [(uu, vv, sz) for uu in range(alpha + 1) for vv in range(2)
               for sz in range(alpha + 1)]
    best = np.full(len(cand_idx), 10 ** 9, dtype=np.int64)
    for rr in range(s + 1):
        for jjj in range(1, alpha + 1):
            rows = np.where((r == rr) & (jj == jjj))[0]
            if len(rows) == 0:
                continue
            h = hist[rows]
            for aa, bb in cand.get((rr, jjj), [(0, 0)]):
                excv = np.array(
                    [0 if (uu == 0 and vv == 0)
                     else max(0, 2 * sz - aa * uu - bb * vv)
                     for uu, vv, sz in classes], dtype=np.int64)
                vals2 = jjj * (bb + aa * (rr - jjj)) + h @ excv
                best[rows] = np.minimum(best[rows], vals2)
    bad = []
    for k in np.where(best > thresh[cand_idx])[0]:
        i = cand_idx[k]
        val, ab = p.row_min_int(U, int(S[i]), int(J[i]))
        if val > thresh[i]:
            bad.append((int(S[i]), int(J[i]), val, ab))
    return bad


def bound_check(s, E, need, univ):
    """Pricing+rainbow bound. Returns (bound, outcome, details) with
    details [(S, max row value, W_S, minF, W_S-minF)] for bad S.
    bound <= need certifies surplus <= need."""
    U = p.indep(s, E)
    full = (1 << s) - 1
    bad = fast_bad_rows2(s, U, need, univ)
    if not bad:
        return need, "priced", []
    rd = FastRainbow(s, E, U)
    if rd.n == 0 or rd.critical_mask(full):
        return need, "rainbow-excluded", []
    byS = defaultdict(int)
    for S, J, val, ab in bad:
        byS[S] = max(byS[S], val)
    bound, details = need, []
    for S, val in byS.items():
        W = val // 2
        mf = 0 if S == full else rd.min_F(s, S)
        details.append((S, val, W, mf, W - mf))
        bound = max(bound, W - mf)
    return bound, ("rainbow-slack" if bound <= need else "FAIL"), details


# ------------------------------------------------------- structured MILP
def structured_infeasible2(s, E, t, S, Wprime, Fprime, excF, capA, capB,
                           tl=120, U=None, fams=None):
    """One structured case (see module docstring). True iff HiGHS
    proves infeasible."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    if U is None:
        U = p.indep(s, E)
    if fams is None:
        fams = rainbow_families(s, E, U)
    m = len(U)
    slack = Wprime - t
    r = slack - sum(excF)
    assert r >= 0
    subS = [j for j in range(m) if U[j] & ~S == 0]
    # Variables x=A, z=B, pp=P indicators, plus excess vars if r>0.
    # No crossing variables: surplus=t follows from weight(P)=Wprime,
    # slack(P,B)=Wprime-t (excess encoding below) and A\\P
    # DegreeCompatible equality, via surplus = weight(P)-slack
    # + sum_{I in A\\P} (|I|-cross_B(I)).
    OX, OZ, OP = 0, m, 2 * m
    OE = 3 * m
    N = OE + (len(subS) if r > 0 else 0)
    eidx = {j: OE + k for k, j in enumerate(subS)}
    rows, lo, hi = [], [], []

    def add(c, l, u):
        rows.append(c); lo.append(l); hi.append(u)

    inter = [[j for j in range(m) if U[i] & U[j]] for i in range(m)]
    sz = [p.w(I) for I in U]
    for i in range(m):  # DegreeCompatible, both directions
        add({OX + i: sz[i], **{OZ + j: -1 for j in inter[i]}}, -np.inf, 0)
        add({OZ + i: sz[i], **{OX + j: -1 for j in inter[i]}}, -np.inf, 0)
        add({OZ + j: 1 for j in inter[i]}, -np.inf, capB)  # cross cap
        add({OX + j: 1 for j in inter[i]}, -np.inf, capA)
    add({OX + i: 1 for i in range(m)}, -np.inf, capA)
    add({OZ + i: 1 for i in range(m)}, -np.inf, capB)
    # surplus <= min(weight(A), weight(B)) by DegreeCompatible
    add({OX + i: sz[i] for i in range(m)}, t, np.inf)
    add({OZ + i: sz[i] for i in range(m)}, t, np.inf)
    for v in range(s):  # coverage, both sides
        add({OX + i: 1 for i in range(m) if U[i] >> v & 1}, 1, np.inf)
        add({OZ + i: 1 for i in range(m) if U[i] >> v & 1}, 1, np.inf)
    for fam in fams:  # rainbow, both sides
        idxs = [i for i in range(m) if fam >> i & 1]
        add({OX + i: 1 for i in idxs}, 1, np.inf)
        add({OZ + i: 1 for i in idxs}, 1, np.inf)
    for i in range(m):  # P subseteq A
        add({OP + i: 1, OX + i: -1}, -np.inf, 0)
    add({OP + i: sz[i] for i in range(m)}, Wprime, Wprime)
    M = max(m, capA, capB)
    Fexc = dict(zip(Fprime, excF))
    for j in range(m):
        hits = {OP + i: 1 for i in inter[j]}
        add({**hits, OZ + j: -sz[j]}, 0, np.inf)  # P dominates B
        if U[j] in Fexc:
            add({OZ + j: 1}, 1, 1)
            add(hits, sz[j] + Fexc[U[j]], sz[j] + Fexc[U[j]])
        elif U[j] & ~S:
            add({OZ + j: 1}, 0, 0)  # F' is exactly B members outside S
        elif r == 0:
            add({**hits, OZ + j: M}, -np.inf, sz[j] + M)  # tight if in B
        else:
            ej = eidx[j]
            add({ej: 1, **{OP + i: -1 for i in inter[j]}, OZ + j: -M},
                -sz[j] - M, np.inf)
            add({ej: 1, **{OP + i: -1 for i in inter[j]},
                 OZ + j: sz[j] + M}, -np.inf, M)
            add({ej: 1, OZ + j: -r}, -np.inf, 0)
    if r > 0:
        add({eidx[j]: 1 for j in subS}, r, r)
    for v in range(s):  # B members inside S cover S (tight ones do)
        if S >> v & 1:
            add({OZ + j: 1 for j in subS if U[j] >> v & 1}, 1, np.inf)
    for i in range(m):  # A\\P equality: cross_B(I) <= |I| if I in A\\P
        add({**{OZ + j: 1 for j in inter[i]},
             OX + i: (M - sz[i]), OP + i: -M}, -np.inf, M)
    for i in range(m):  # P minimal: crosses a B member inside S
        cand = [j for j in inter[i] if U[j] & ~S == 0]
        add({**{OZ + j: 1 for j in cand}, OP + i: -1}, 0, np.inf)
    A = lil_matrix((len(rows), N), dtype=float)
    for i, c in enumerate(rows):
        for k, v in c.items():
            A[i, k] = v
    ub = np.ones(N)
    if r > 0:
        ub[OE:] = r
    res = milp(np.zeros(N), integrality=np.ones(N),
               bounds=Bounds(np.zeros(N), ub),
               constraints=LinearConstraint(A.tocsr(), lo, hi),
               options={'time_limit': tl, 'mip_rel_gap': 0})
    return res.status == 2


def crit_families(s, E, U, rd, S):
    """Inclusion-minimal rainbow families over U for the critical
    colourings of S (no rainbow independent set contained in S)."""
    crit = rd.critical_mask(S)
    if not crit:
        return []
    cols = set()
    for col in p41.proper_colourings(s, E):
        mp, nxt, can = {}, 0, []
        for c in col:
            if c not in mp:
                mp[c] = nxt
                nxt += 1
            can.append(mp[c])
        cols.add(tuple(can))
    cols = sorted(cols)
    total = 8 * ((rd.n + 7) // 8)
    crit_idx = [k for k in range(rd.n) if crit >> (total - 1 - k) & 1]
    Uarr = np.array(U, dtype=np.int64)
    fams = set()
    for k in crit_idx:
        cmasks = [0, 0, 0]
        for v, c in enumerate(cols[k]):
            cmasks[c] |= 1 << v
        rain = ((Uarr & cmasks[0]) != 0) & ((Uarr & cmasks[1]) != 0) \
            & ((Uarr & cmasks[2]) != 0)
        mask = 0
        for i in np.where(rain)[0]:
            mask |= 1 << int(i)
        fams.add(mask)
    kept = []
    for m in sorted(fams, key=lambda m: bin(m).count("1")):
        if any(m | kk == m for kk in kept):
            continue
        kept.append(m)
    return kept


def structured_general(s, E, t, S, Wprime, capA, capB, tl=120,
                       U=None, fams=None, rd=None):
    """Structured case without enumerating F': f = non-tight B
    indicator, exc = excess variables, sum exc = slack.  Used when
    F' enumeration would give many cases (sparse residual models).
    True iff HiGHS proves infeasible."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    if U is None:
        U = p.indep(s, E)
    if fams is None:
        fams = rainbow_families(s, E, U)
    if rd is None:
        rd = FastRainbow(s, E, U)
    m = len(U)
    slack = Wprime - t
    OX, OZ, OP, OF, OE = 0, m, 2 * m, 3 * m, 4 * m
    N = 5 * m
    rows, lo, hi = [], [], []

    def add(c, l, u):
        rows.append(c); lo.append(l); hi.append(u)

    inter = [[j for j in range(m) if U[i] & U[j]] for i in range(m)]
    sz = [p.w(I) for I in U]
    for i in range(m):
        add({OX + i: sz[i], **{OZ + j: -1 for j in inter[i]}}, -np.inf, 0)
        add({OZ + i: sz[i], **{OX + j: -1 for j in inter[i]}}, -np.inf, 0)
        add({OZ + j: 1 for j in inter[i]}, -np.inf, capB)
        add({OX + j: 1 for j in inter[i]}, -np.inf, capA)
    add({OX + i: 1 for i in range(m)}, -np.inf, capA)
    add({OZ + i: 1 for i in range(m)}, -np.inf, capB)
    add({OX + i: sz[i] for i in range(m)}, t, np.inf)
    add({OZ + i: sz[i] for i in range(m)}, t, np.inf)
    for v in range(s):
        add({OX + i: 1 for i in range(m) if U[i] >> v & 1}, 1, np.inf)
        add({OZ + i: 1 for i in range(m) if U[i] >> v & 1}, 1, np.inf)
    for fam in fams:
        idxs = [i for i in range(m) if fam >> i & 1]
        add({OX + i: 1 for i in idxs}, 1, np.inf)
        add({OZ + i: 1 for i in idxs}, 1, np.inf)
    for i in range(m):
        add({OP + i: 1, OX + i: -1}, -np.inf, 0)
    add({OP + i: sz[i] for i in range(m)}, Wprime, Wprime)
    M = max(m, capA, capB)
    full = (1 << s) - 1
    T = full & ~S
    for j in range(m):
        hits = {OP + i: 1 for i in inter[j]}
        add({**hits, OZ + j: -sz[j]}, 0, np.inf)  # P dominates B
        # exc = hits-|J| if J in B else 0; f=1 iff exc>=1
        add({OE + j: 1, **{OP + i: -1 for i in inter[j]}, OZ + j: -M},
            -sz[j] - M, np.inf)
        add({OE + j: 1, **{OP + i: -1 for i in inter[j]},
             OZ + j: sz[j] + M}, -np.inf, M)
        add({OE + j: 1, OF + j: -max(slack, 1)}, -np.inf, 0)
        add({OF + j: 1, OE + j: -1}, -np.inf, 0)
        add({OF + j: 1, OZ + j: -1}, -np.inf, 0)
        if U[j] & ~S:  # outside S: non-tight if in B
            add({OF + j: 1, OZ + j: -1}, 0, 0)
    add({OE + j: 1 for j in range(m)}, slack, slack)
    for v in range(s):
        if S >> v & 1:  # B members inside S cover S
            add({OZ + j: 1 for j in range(m)
                 if U[j] & ~S == 0 and U[j] >> v & 1}, 1, np.inf)
        if T >> v & 1:  # F' covers full\\S
            add({OF + j: 1 for j in range(m) if U[j] >> v & 1}, 1, np.inf)
    for fam in crit_families(s, E, U, rd, S):  # F' rainbow-covers crit
        add({OF + i: 1 for i in range(m) if fam >> i & 1}, 1, np.inf)
    for i in range(m):  # A\\P equality
        add({**{OZ + j: 1 for j in inter[i]},
             OX + i: (M - sz[i]), OP + i: -M}, -np.inf, M)
    for i in range(m):  # P minimal
        cand = [j for j in inter[i] if U[j] & ~S == 0]
        add({**{OZ + j: 1 for j in cand}, OP + i: -1}, 0, np.inf)
    A = lil_matrix((len(rows), N), dtype=float)
    for i, c in enumerate(rows):
        for k, v in c.items():
            A[i, k] = v
    ub = np.ones(N)
    ub[OE:] = max(slack, 0)
    res = milp(np.zeros(N), integrality=np.ones(N),
               bounds=Bounds(np.zeros(N), ub),
               constraints=LinearConstraint(A.tocsr(), lo, hi),
               options={'time_limit': tl, 'mip_rel_gap': 0})
    return res.status == 2


def fprime_cases(s, U, rd, S, slack):
    """(F', excess pattern) cases: F' covers full\\S and critical
    colourings, |F'| <= slack, excesses >=1 summing to <= slack.
    Returns None if slack > 2 (unhandled, reported as open)."""
    if slack > 2:
        return None
    full = (1 << s) - 1
    T = full & ~S
    if S == full:
        return [((), ())]
    crit = rd.critical_mask(S)
    cands = [J for J in U if J & ~S]
    out = []
    for k in range(1, slack + 1):
        for F in itertools.combinations(cands, k):
            if any(not any(J >> v & 1 for J in F)
                   for v in range(s) if T >> v & 1):
                continue
            if crit:
                cov = 0
                for J in F:
                    cov |= rd.mask[J] & crit
                if cov != crit:
                    continue
            # excess patterns: each >=1, sum <= slack
            def gen(rem, left, prefix):
                if left == 0:
                    yield tuple(prefix)
                    return
                for x in range(1, rem - left + 2):
                    yield from gen(rem - x, left - 1, prefix + [x])
            for exc in gen(slack, k, []):
                out.append((F, exc))
    return out


def stabiliser_orbits(ell, s, E, S, cases):
    """Reduce (F',exc) cases to orbits under perms in the dihedral x
    exterior group preserving E and S."""
    if len(cases) <= 1:
        return cases
    Eset = {tuple(sorted(e)) for e in E}
    perms = []
    for perm in p.dihedral_ext_group(ell, s):
        if {tuple(sorted((perm[a], perm[b]))) for a, b in E} != Eset:
            continue
        Sp = 0
        for v in range(s):
            if S >> v & 1:
                Sp |= 1 << perm[v]
        if Sp == S:
            perms.append(perm)
    if len(perms) <= 1:
        return cases

    def apply(perm, mask):
        out = 0
        for v in range(s):
            if mask >> v & 1:
                out |= 1 << perm[v]
        return out

    seen, reps = set(), []
    for F, exc in cases:
        key = tuple(sorted(zip(F, exc)))
        if key in seen:
            continue
        reps.append((F, exc))
        for perm in perms:
            seen.add(tuple(sorted((apply(perm, J), x)
                                   for J, x in zip(F, exc))))
    return reps


def structured_cases(name, s, ell, e, E, bound, details, allow):
    """All structured MILP cases for a failing model, plus a list of
    unhandled (S,t,W') with slack>2. Case = (t,S,W',F',exc,capA,capB)."""
    need = allow - e
    U = p.indep(s, E)
    rd = FastRainbow(s, E, U)
    cases, unhandled = [], []
    for S, val, W, mf, bS in details:
        if bS <= need:
            continue
        for t in range(need + 1, bound + 1):
            if bS < t:
                continue
            caps = [(a - 1, 40 - s - a - 1) for a in range(1, 40 - s)
                    if a * (40 - s - a) + e + t >= TARGET]
            if not caps:
                continue
            for Wprime in range(t + mf, W + 1):
                slack = Wprime - t
                fc = fprime_cases(s, U, rd, S, slack)
                if fc is None:
                    unhandled.append((S, t, Wprime, slack))
                    continue
                fc = stabiliser_orbits(ell, s, E, S, fc)
                if len(fc) > 40:
                    # many F' cases: one general MILP per cap pair
                    for capA, capB in caps:
                        cases.append(("gen", t, S, Wprime, (), (),
                                      capA, capB))
                else:
                    for F, exc in fc:
                        for capA, capB in caps:
                            cases.append(("enum", t, S, Wprime, F, exc,
                                          capA, capB))
    return cases, unhandled


# --------------------------------------------------------------- workers
UNIV = {}
ELL = {}


def _init(univ, ell):
    global UNIV, ELL
    UNIV, ELL = univ, ell


def _price_work(task):
    name, s, e, E, allow = task
    bound, outcome, details = bound_check(s, E, allow - e, UNIV[name][e])
    return name, e, bound, outcome, E, details


def _cases_work(task):
    name, s, e, E, bound, details, allow = task
    cases, unhandled = structured_cases(
        name, s, ELL[name], e, E, bound, details, allow)
    return name, s, e, E, cases, unhandled


_CACHE = {}


def _chunk_work(task):
    """A chunk of structured cases of one model (case-level parallel
    for load balance; sparse models have hundreds of cases)."""
    mid, name, s, e, E, chunk, tl = task
    key = (s, tuple(E))
    if key not in _CACHE:
        U = p.indep(s, E)
        _CACHE[key] = (U, rainbow_families(s, E, U), FastRainbow(s, E, U))
    U, fams, rd = _CACHE[key]
    open_cases = []
    for kind, t, S, Wprime, F, exc, capA, capB in chunk:
        if kind == "gen":
            ok = structured_general(s, E, t, S, Wprime, capA, capB,
                                     tl=tl, U=U, fams=fams, rd=rd)
        else:
            ok = structured_infeasible2(s, E, t, S, Wprime, F, exc,
                                         capA, capB, tl=tl, U=U, fams=fams)
        if not ok:
            open_cases.append((kind, t, S, Wprime, F, exc, capA, capB))
    return mid, len(chunk), open_cases


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only", type=str, default=None,
                    help="only branches whose name contains this")
    ap.add_argument("--skip-structured", action="store_true")
    ap.add_argument("--milp-tl", type=int, default=120)
    args = ap.parse_args()
    t_start = time.time()
    allok = True
    cases = [c for c in PRICING_CASES
             if args.only is None or args.only in c[0]]

    print("allowances: s7=22 (bound 21), s8=38, s9=54, s10=69; "
          "s11 degree-average excluded (40*29=1160<1180)")
    print("generic/universe refined bounds (coverage+slack):")
    for label, s, make_U, q in GENERIC_CHECKS:
        U = make_U()
        ok, wnf, wf, fail = p44.refined_check(s, U, q)
        allok = allok and ok
        print(f"  {label}: |U|={len(U)} surplus<={q} "
              f"(worst nonfull row {wnf}<= {2*q+2}, full row {wf}<= {2*q+1})"
              f" {'OK' if ok else 'FAIL ' + str(fail)}", flush=True)

    if args.only is None:
        print("no-model checks:")
        for name, s, ell, es, alpha, edgeless, star in NONE_CASES:
            cnt = Counter(e for e, _ in p41.gen_models_sorted(
                s, ell, es, alpha, edgeless, star))
            print(f"  {name}: generated {dict(sorted(cnt.items())) or 'none'}",
                  flush=True)
            allok = allok and not cnt

    # pricing stage
    univ, ellmap, tasks, univ_cache = {}, {}, [], {}
    for name, s, ell, es, alpha, edgeless, star, allow in cases:
        reps, cnt = p41.orbit_reps(s, ell, es, alpha, edgeless, star)
        print(f"{name}: generated {dict(sorted(cnt.items()))}, orbits "
              f"{dict(sorted(Counter(e for e, _ in reps).items()))}",
              flush=True)
        U_univ = p41.UNIVERSES[name]()
        univ[name] = {}
        for e in es:
            key = (tuple(U_univ), allow - e)
            if key not in univ_cache:
                univ_cache[key] = univ_arrays(
                    p41.bad_rows(s, U_univ, allow - e)[0])
            univ[name][e] = univ_cache[key]
        print(f"{name}: universe bad rows "
              f"{ {e: len(univ[name][e][0]) for e in es} }", flush=True)
        ellmap[name] = ell
        tasks += [(name, s, e, E, allow) for (e, _), E in reps.items()]
    print(f"total orbit models to check: {len(tasks)}", flush=True)

    results = defaultdict(list)
    if args.jobs > 1:
        with Pool(args.jobs, initializer=_init,
                  initargs=(univ, ellmap)) as pool:
            for k, r in enumerate(pool.imap_unordered(
                    _price_work, tasks, chunksize=8)):
                results[(r[0], r[1])].append(r)
                if (k + 1) % 10000 == 0:
                    print(f"  pricing progress {k+1}/{len(tasks)} "
                          f"[{time.time()-t_start:.0f}s]", flush=True)
    else:
        _init(univ, ellmap)
        for task in tasks:
            r = _price_work(task)
            results[(r[0], r[1])].append(r)
    print(f"pricing stage done [{time.time()-t_start:.0f}s]", flush=True)

    fails = []
    for name, s, ell, es, alpha, edgeless, star, allow in cases:
        for e in es:
            rs = results.get((name, e), [])
            if not rs:
                print(f"{name} e={e}: no models")
                allok = False
                continue
            need = allow - e
            bad = [r for r in rs if r[2] > need]
            fails += [(name, s, e, r[4], r[2], r[5], allow) for r in bad]
            outcomes = Counter(r[3] for r in rs)
            deficits = Counter(r[2] - need for r in bad)
            print(f"{name} e={e}: orbits={len(rs)} outcomes="
                  f"{dict(sorted(outcomes.items()))} need={need}"
                  + (f" deficits={dict(sorted(deficits.items()))}"
                     if bad else "")
                  + f" {'OK' if not bad else 'structured stage'}",
                  flush=True)
    print(f"pricing+rainbow fails: {len(fails)} orbit models", flush=True)

    # structured MILP stage (case-level parallel)
    if fails and not args.skip_structured:
        ctasks = [(name, s, e, E, bound, details, allow)
                  for name, s, e, E, bound, details, allow in fails]
        if args.jobs > 1:
            with Pool(args.jobs, initializer=_init,
                      initargs=(univ, ellmap)) as pool:
                models = pool.map(_cases_work, ctasks, chunksize=4)
        else:
            _init(univ, ellmap)
            models = [_cases_work(t) for t in ctasks]
        chunks, model_open, model_cases = [], {}, {}
        for mid, (name, s, e, E, mcases, unhandled) in enumerate(models):
            model_cases[mid] = len(mcases)
            model_open[mid] = [("unhandled-slack", u) for u in unhandled]
            for st in range(0, len(mcases), 4):
                chunks.append((mid, name, s, e, E,
                               mcases[st:st + 4], args.milp_tl))
        total_cases = sum(model_cases.values())
        print(f"structured stage: {len(models)} models, "
              f"{total_cases} MILP cases in {len(chunks)} chunks",
              flush=True)
        dist = defaultdict(lambda: [0, 0])
        for name, s, e, E, mcases, unhandled in models:
            dist[(name, e)][0] += 1
            dist[(name, e)][1] += len(mcases)
        for (name, e), (nm, nc) in sorted(dist.items()):
            print(f"  cases {name} e={e}: {nm} models, {nc} cases",
                  flush=True)
        done_cases = 0
        if args.jobs > 1:
            pool = Pool(args.jobs, initializer=_init,
                        initargs=(univ, ellmap))
            it = pool.imap_unordered(_chunk_work, chunks, chunksize=1)
        else:
            it = map(_chunk_work, chunks)
        for mid, nchunk, open_cases in it:
            done_cases += nchunk
            model_open[mid] += open_cases
            if done_cases % 200 < 8 or done_cases == total_cases:
                print(f"  structured progress {done_cases}/{total_cases} "
                      f"cases [{time.time()-t_start:.0f}s]", flush=True)
        if args.jobs > 1:
            pool.close()
            pool.join()
        by_branch = defaultdict(lambda: [0, 0, 0])  # models, cases, open
        for mid, (name, s, e, E, mcases, unhandled) in enumerate(models):
            by_branch[(name, e)][0] += 1
            by_branch[(name, e)][1] += len(mcases)
            if model_open[mid]:
                by_branch[(name, e)][2] += 1
                allok = False
                print(f"structured {name} e={e} E={E}: NOT closed, "
                      f"{len(model_open[mid])} open cases, first: "
                      f"{model_open[mid][:3]}", flush=True)
        for (name, e), (nm, nc, nopen) in sorted(by_branch.items()):
            print(f"structured {name} e={e}: {nm} models, {nc} MILP cases, "
                  f"{'all infeasible' if nopen == 0 else str(nopen) + ' models NOT closed'}",
                  flush=True)
    elif fails:
        allok = False
        print("structured stage skipped; fails remain open")

    scope = "n=40 closed (s=8,9,10 within allowance)" \
        if args.only is None else f"branches matching {args.only!r} closed"
    print(f"{'ALL OK: ' + scope if allok else 'SOME CHECKS FAILED'}"
          f"  [{time.time()-t_start:.0f}s]")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
