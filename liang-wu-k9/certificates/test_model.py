#!/usr/bin/env python3
"""Validate segment criterion vs exact longest path, and token DP vs
brute-force mu enumeration, on all small shapes / random X."""
import itertools, random
from charge_check_generalized import gen_shapes, build, residual_ok, ShapeDP, constraints

def longest_path(adj, verts):
    verts = set(verts); best = 0
    def dfs(v, seen, length):
        nonlocal best
        best = max(best, length)
        for w in adj[v]:
            if w in verts and w not in seen:
                seen.add(w); dfs(w, seen, length + 1); seen.discard(w)
    for v in verts:
        dfs(v, {v}, 1)
    return best

def residual_ok_exact(S, D):
    adj = S['adj']; removed = set(D)
    for d in D: removed.update(adj[d])
    rest = [v for v in adj if v not in removed]
    return longest_path(adj, rest) <= 8

random.seed(1)
shapes = [s for s in gen_shapes(14)]
print('shapes m<=14', len(shapes))
bad = 0; tested = 0
for shape in shapes:
    S = build(shape)
    if any(d > 3 for d in S['deg'].values()): continue
    q = S['q']
    for k in range(0, 3):
        for D in itertools.combinations(range(q), k):
            tested += 1
            if residual_ok(S, D) != residual_ok_exact(S, D):
                bad += 1
                if bad <= 10: print('SEG MISMATCH', shape, D,
                                     residual_ok(S, D), residual_ok_exact(S, D))
print('segment tests', tested, 'mismatches', bad)

# DP vs brute force
def brute_max(S, weight, xset):
    cons, _ = constraints(S)
    points = S['points']; deg = S['deg']
    best = -10**9
    caps = [3 - deg[p] for p in points]
    for mus in itertools.product(*[range(c+1) for c in caps]):
        mu = dict(zip(points, mus))
        if any(mu[p] < 1 for p in xset): continue
        ok = True
        for cg, coeffs, bound in cons:
            if sum(c * mu[p] for p, c in coeffs.items()) > bound:
                ok = False; break
        if not ok: continue
        val = sum(weight.get(p, 0) * (mu[p] - (1 if p in xset else 0)) for p in points)
        best = max(best, val)
    return best

bad = 0; tested = 0
small = [s for s in gen_shapes(11)]
for shape in small:
    S = build(shape)
    if any(d > 3 for d in S['deg'].values()): continue
    if any(r > 5 for r in S['rP'].values()): continue
    if len(S['points']) > 9: continue
    dp = ShapeDP(S)
    for trial in range(6):
        xset = frozenset(random.sample(S['points'],
                                        random.randint(0, min(2, len(S['points'])))))
        weight = {p: random.randint(0, 1) for p in S['points']}
        a = dp.max_weight(weight, xset)
        b = brute_max(S, weight, xset)
        tested += 1
        if a != b:
            bad += 1
            if bad <= 10: print('DP MISMATCH', shape, xset, weight, a, b)
print('dp tests', tested, 'mismatches', bad)
