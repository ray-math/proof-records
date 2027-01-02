#!/usr/bin/env python3
"""Check final Sec.3 delta classification against generalized+cap shapes.

For every base shape m<=20 with s'>0, compute the DP upper bound ub on
B(empty) (same three bounds as charge_check_generalized).  Report
shapes with ub >= s'-1, i.e. where delta=s'-B could be <=1.
Expected: only (m,iota,s')=(14,2,2) and (8,1,3) shapes (plus m=1
iota=0 special, handled by interval counting in final Sec.4.1).
"""
import itertools
from multiprocessing import Pool
from charge_check_generalized import (gen_shapes, build, iota_and_optD,
                                      ShapeDP, token_bound)

def ub_empty(shape):
    S = build(shape)
    if any(d > 3 for d in S['deg'].values()): return None
    if any(r > 5 for r in S['rP'].values()): return None
    iota, optD = iota_and_optD(S)
    if iota is None: return None
    fam, q, mult, m = S['fam'], S['q'], S['mult'], S['m']
    sp = 2*m - 13*iota + (2 if fam == 'cycle' and q == 12 and sum(mult) == 0 else 0)
    if sp <= 0: return None
    if m == 1: return (shape, m, iota, sp, 4, 'special-m1')
    points = S['points']; pidx = {p: i for i, p in enumerate(points)}
    adj = S['adj']
    covers = []
    for D in optD:
        Dset = set(D); mask = 0
        for p in points:
            if p in Dset or any(p in adj[d] for d in Dset):
                mask |= 1 << pidx[p]
        covers.append((D, mask))
    cover_masks = [mask for _, mask in covers]
    def coverable(mask):
        return any(mask & ~cm == 0 for cm in cover_masks)
    incompat = [p for p in points if not coverable(1 << pidx[p])]
    if incompat: t = 1
    else:
        t = 99
        for Y in itertools.combinations(points, 2):
            if not coverable((1 << pidx[Y[0]]) | (1 << pidx[Y[1]])):
                t = 2; break
        if t == 99:
            for Y in itertools.combinations(points, 3):
                mm = 0
                for p in Y: mm |= 1 << pidx[p]
                if not coverable(mm):
                    t = 3; break
    if t == 99:
        return (shape, m, iota, sp, 0, 'no-blocked-support')
    dp = ShapeDP(S)
    dmax = dp.max_weight({p: 1 for p in points}, frozenset())
    ub = dmax // t
    incompat_set = set(incompat)
    imax = dp.max_weight({p: (1 if p in incompat_set else 0) for p in points},
                         frozenset())
    ub = min(ub, imax + (dmax - imax) // 2)
    dout = 10**9
    for D, cm in covers:
        Dset = set(D)
        w_o = {p: (0 if (p in Dset or any(p in adj[d] for d in Dset)) else 1)
               for p in points}
        dout = min(dout, dp.max_weight(w_o, frozenset()))
    ub = min(ub, dout)
    return (shape, m, iota, sp, ub, f't={t} dmax={dmax} imax={imax} dout={dout}')

if __name__ == '__main__':
    shapes = gen_shapes(20)
    # m=29, ell<=1 path shapes: the only m>=21 path cases where the
    # crude token bound gives margin s'-d=1 instead of >=2 (README).
    shapes.append(('path', 30, tuple([0] * 30)))
    for pos in range(15):
        mult = [0] * 29; mult[pos] = 1
        shapes.append(('path', 29, tuple(mult)))
    rows = []
    with Pool(4) as pool:
        for row in pool.imap_unordered(ub_empty, shapes, chunksize=64):
            if row is not None:
                rows.append(row)
    print('shapes with s>0:', len(rows))
    bad = [r for r in rows if r[4] >= r[3] - 1]
    print('shapes with ub>=s-1:', len(bad))
    for r in sorted(bad, key=lambda r: (r[3], r[1], str(r[0]))):
        print(r)
