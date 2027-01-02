#!/usr/bin/env python3
"""Finite certificate for Liang-Wu P9-isolation k=9, holes 1/2.

Enumerates branch-vertex decompositions in an E7 graph (m=13a+7, iota=2a+1)
with u(v)=r(v)-h(v) in {6,7}, deg v in {3,4}, and checks iota<=2a
(u=7: whole graph; u=6, beta=0: whole graph with H an edge;
 u=6, beta>=1, b_H=1: residual graph after choosing H attachment,
     budget 2t+2p, H part paid by saving lemma).
See README.md for the reduction proving this enumeration is complete.
"""
import itertools, sys, time
from functools import lru_cache

# ---------- component templates ----------
# kind: ('C12',) ('C13',) ('C12+',) ('zero',) ('edge',)
def comp_template(kind):
    if kind == 'C12':
        n = 12; edges = [(i, (i+1) % 12) for i in range(12)]
        autos = []
        for s in range(12):
            autos.append(tuple((i+s) % 12 for i in range(12)))
            autos.append(tuple((s-i) % 12 for i in range(12)))
        return n, edges, autos
    if kind == 'C13':
        n = 13; edges = [(i, (i+1) % 13) for i in range(13)]
        autos = []
        for s in range(13):
            autos.append(tuple((i+s) % 13 for i in range(13)))
            autos.append(tuple((s-i) % 13 for i in range(13)))
        return n, edges, autos
    if kind == 'C12+':
        n = 13; edges = [(i, (i+1) % 12) for i in range(12)] + [(0, 12)]
        autos = [tuple(list(range(12)) + [12]),
                 tuple([(-i) % 12 for i in range(12)] + [12])]
        return n, edges, autos
    if kind == 'zero':
        return 1, [], [(0,)]
    if kind == 'edge':
        return 2, [(0, 1)], [(0, 1), (1, 0)]
    raise ValueError(kind)

TEMPLATES = {k: comp_template(k) for k in ['C12', 'C13', 'C12+', 'zero', 'edge']}

@lru_cache(maxsize=None)
def patterns(kind, d, b, Delta):
    """Orbit representatives of boundary edge sets {(neighbor i, vertex x)},
    |set|=b, no duplicate pair, deg(x)+incident<=Delta."""
    n, edges, autos = TEMPLATES[kind]
    ideg = [0]*n
    for a, c in edges:
        ideg[a] += 1; ideg[c] += 1
    pairs = [(i, x) for i in range(d) for x in range(n)
             if ideg[x] + 1 <= Delta]
    reps = {}
    if kind in ('C12', 'C13'):
        # rotation: some representative has an attachment at vertex 0
        first = [pr for pr in pairs if pr[1] == 0]
        rest = [pr for pr in pairs if pr[1] != 0]
        combos = []
        for f in first:
            for others in itertools.combinations(rest, b-1):
                combos.append((f,) + others)
        # patterns with >=2 edges at vertex 0 are generated multiple
        # times; canonical dedupe below handles it
    else:
        combos = itertools.combinations(pairs, b)
    for combo in combos:
        # incident cap per vertex
        cnt = {}
        ok = True
        for i, x in combo:
            cnt[x] = cnt.get(x, 0) + 1
            if ideg[x] + cnt[x] > Delta:
                ok = False; break
        if not ok:
            continue
        # zero/edge: at most one edge per neighbor automatically (pairs distinct,
        # but zero has one vertex so (i,0) distinct i fine)
        canon = min(tuple(sorted((i, g[x]) for i, x in combo)) for g in autos)
        reps[canon] = canon
    return sorted(reps.values())

# ---------- iota decision ----------
class Iota:
    def __init__(self, adj):
        self.adj = adj  # list of int masks, includes self? no
        self.n = len(adj)
        self.closed = [adj[i] | (1 << i) for i in range(self.n)]
        self.memo = {}

    def components(self, mask):
        comps = []
        m = mask
        while m:
            lsb = m & -m
            comp = 0; stack = [lsb.bit_length()-1]; seen = lsb
            while stack:
                v = stack.pop(); comp |= 1 << v
                nb = self.adj[v] & mask & ~seen
                while nb:
                    l = nb & -nb; seen |= l
                    stack.append(l.bit_length()-1); nb ^= l
            comps.append(comp); m &= ~comp
        return comps

    def find_p9(self, mask):
        # DFS path of 9 vertices; return list or None
        adj = self.adj
        path = []
        def dfs(v, used):
            path.append(v)
            if len(path) == 9:
                return True
            nb = adj[v] & mask & ~used
            while nb:
                l = nb & -nb; w = l.bit_length()-1; nb ^= l
                if dfs(w, used | (1 << w)):
                    return True
            path.pop()
            return False
        m = mask
        while m:
            l = m & -m; s = l.bit_length()-1; m ^= l
            if dfs(s, 1 << s):
                return list(path)
        return None

    def le(self, mask, k):
        if k < 0:
            return False
        if mask == 0:
            return True
        key = (mask, k)
        if key in self.memo:
            return self.memo[key]
        comps = self.components(mask)
        if len(comps) > 1:
            # distribute budget; largest first
            comps.sort(key=lambda c: -bin(c).count('1'))
            res = self._dist(comps, 0, k)
            self.memo[key] = res
            return res
        p = self.find_p9(mask)
        if p is None:
            self.memo[key] = True
            return True
        if k == 0:
            self.memo[key] = False
            return False
        # Any isolating set meets N[P9]. Branch on those vertices,
        # middle of the path first (heuristic; completeness needs all).
        cand_mask = 0
        for v in p:
            cand_mask |= self.closed[v]
        cand_mask &= mask
        order = [p[4], p[3], p[5], p[2], p[6], p[1], p[7], p[0], p[8]]
        rest = []
        m = cand_mask
        while m:
            l = m & -m; w = l.bit_length()-1; m ^= l
            if w not in order:
                rest.append(w)
        rest.sort(key=lambda w: -bin(self.adj[w] & mask).count('1'))
        order = order + rest
        res = False
        for v in order:
            if self.le(mask & ~self.closed[v], k-1):
                res = True; break
        self.memo[key] = res
        return res

    def _dist(self, comps, idx, k):
        if idx == len(comps):
            return True
        if idx == len(comps) - 1:
            return self.le(comps[idx], k)
        # try allocations near the expected 2|comp|/13 first (proving a
        # too-small allocation impossible is the expensive direction)
        est = round(2 * bin(comps[idx]).count('1') / 13)
        for kk in sorted(range(k+1), key=lambda x: (abs(x-est), x)):
            if self.le(comps[idx], kk) and self._dist(comps, idx+1, k-kk):
                return True
        return False

def build_graph(d, internal, comp_list):
    """comp_list: list of (kind, pattern). Vertex 0=v, 1..d neighbors,
    then component vertices. Returns adj masks."""
    offsets = []
    n = 1 + d
    for kind, pat in comp_list:
        offsets.append(n)
        n += TEMPLATES[kind][0]
    adj = [0]*n
    def add(a, b):
        adj[a] |= 1 << b; adj[b] |= 1 << a
    for i in range(d):
        add(0, 1+i)
    for i, j in internal:
        add(1+i, 1+j)
    for (kind, pat), off in zip(comp_list, offsets):
        for a, b in TEMPLATES[kind][1]:
            add(off+a, off+b)
        for i, x in pat:
            add(1+i, off+x)
    return adj

def claims_ok(adj, Delta, stub_neighbour=None):
    """Claims 2/3 and Delta. If stub_neighbour=wH (u6 residual mode),
    the omitted H attachment vertex is a stub adjacent only to wH with
    placeholder degree 3 (actual degree >=2; it lies in no triangle
    since b_H=1, and is not a leaf, so this never filters a valid
    original graph)."""
    n = len(adj)
    deg = [bin(a).count('1') for a in adj]
    if stub_neighbour is not None:
        deg[1+stub_neighbour] += 1
    if max(deg) > Delta:
        return False
    # Claim 2: at most one leaf neighbour per vertex
    for v in range(n):
        leaves = 0; nb = adj[v]
        while nb:
            l = nb & -nb; w = l.bit_length()-1; nb ^= l
            if deg[w] == 1:
                leaves += 1
                if leaves > 1:
                    return False
    # Claim 3: no triangle with two degree-2 vertices
    for v in range(n):
        nb = []
        m = adj[v]
        while m:
            l = m & -m; nb.append(l.bit_length()-1); m ^= l
        for a, b in itertools.combinations(nb, 2):
            if adj[a] >> b & 1:
                if sum(1 for x in (v, a, b) if deg[x] == 2) >= 2:
                    return False
    return True

# ---------- enumeration ----------
def internal_graphs(d, e):
    pairs = list(itertools.combinations(range(d), 2))
    return list(itertools.combinations(pairs, e))

def enumerate_case(u, d, e, p, t, z, mode):
    """mode: 'u7' whole graph; 'u6b0' whole graph H=edge;
             'u6res' residual after H attachment choice (H omitted,
                     one neighbour w_H removed), budget 2t+2p.
    Yields (adj, budget, info)."""
    Delta = d if d == 4 else 3
    B = u + p - d - e
    # component kinds list (excluding H in u6res; including edge in u6b0)
    # boundary count options per component
    comp_specs = []  # (kind_options, bmin)
    for _ in range(p):
        comp_specs.append((['C12'], 3))
    for _ in range(t):
        comp_specs.append((['C13', 'C12+'], 1))
    for _ in range(z):
        comp_specs.append((['zero'], 1))
    if mode == 'u6b0':
        comp_specs.append((['edge'], 1))
    # H boundary in u6res is 1, so boundary to listed comps is B-1
    B_listed = B - 1 if mode in ('u6res','u6bad') else B
    ncomp = len(comp_specs)
    # distributions of boundary counts
    def dists(idx, remaining, cur):
        if idx == ncomp:
            if remaining == 0:
                yield tuple(cur)
            return
        bmin = comp_specs[idx][1]
        # max: remaining minus mins of rest
        rest_min = sum(comp_specs[j][1] for j in range(idx+1, ncomp))
        for b in range(bmin, remaining - rest_min + 1):
            cur.append(b)
            yield from dists(idx+1, remaining-b, cur)
            cur.pop()
    for internal in internal_graphs(d, e):
        intdeg = [0]*d
        for i, j in internal:
            intdeg[i] += 1; intdeg[j] += 1
        # Claim3 at v: internal edge endpoints not both degree 2.
        # degree s_i = 1+intdeg_i+B_i; checked after B_i known.
        cap = [Delta - 1 - intdeg[i] for i in range(d)]  # max B_i
        if any(c < 0 for c in cap):
            continue
        for bdist in dists(0, B_listed, []):
            # choose kind+pattern per component, nondecreasing within
            # identical spec groups to avoid permutations
            options = []
            for idx, (kinds, _) in enumerate(comp_specs):
                opts = []
                for kind in kinds:
                    for pat in patterns(kind, d, bdist[idx], Delta):
                        opts.append((kind, pat))
                options.append(opts)
            # recursion over components with neighbour caps
            chosen = [None]*ncomp
            def rec(idx, Bi, prev_key):
                if idx == ncomp:
                    # neighbour degrees / leaf count
                    s = [1 + intdeg[i] + Bi[i] for i in range(d)]
                    if sum(1 for x in s if x == 1) > 1:
                        return
                    # Claim3 triangles v-i-j
                    for i, j in internal:
                        if s[i] == 2 and s[j] == 2:
                            return
                    if mode in ('u6res','u6bad'):
                        # w_H: neighbour carrying H edge; its total B_i
                        # (listed + 1 for H) must respect cap; s_i recomputed
                        for wH in range(d):
                            if Bi[wH] + 1 > cap[wH]:
                                continue
                            s2 = list(s); s2[wH] += 1
                            if sum(1 for x in s2 if x == 1) > 1:
                                continue
                            bad = False
                            for i, j in internal:
                                if s2[i] == 2 and s2[j] == 2:
                                    bad = True
                            if bad:
                                continue
                            adj = build_graph(d, internal, chosen)
                            # remove w_H (vertex 1+wH): residual graph
                            # keep vertex but isolate it (mask excludes it)
                            mask = (1 << len(adj)) - 1
                            if mode == 'u6res':
                                mask &= ~(1 << (1+wH))
                            yield adj, mask, 2*t + 2*p, (internal, bdist, wH)
                    else:
                        adj = build_graph(d, internal, chosen)
                        mask = (1 << len(adj)) - 1
                        a = p + t
                        yield adj, mask, 2*a, (internal, bdist)
                    return
                # group identity for nondecreasing: same spec and same b
                same_group = (idx > 0 and comp_specs[idx] == comp_specs[idx-1]
                              and bdist[idx] == bdist[idx-1])
                for oi, (kind, pat) in enumerate(options[idx]):
                    key = oi
                    if same_group and prev_key is not None and key < prev_key:
                        continue
                    add = [0]*d
                    for i, x in pat:
                        add[i] += 1
                    if any(Bi[i] + add[i] > cap[i] for i in range(d)):
                        continue
                    chosen[idx] = (kind, pat)
                    yield from rec(idx+1, [Bi[i]+add[i] for i in range(d)], key)
                    chosen[idx] = None
            yield from rec(0, [0]*d, None)

def tuples_for(u, d):
    Delta = d
    res = []
    for e in range(0, d*(d-1)//2 + 1):
        for p in range(0, 4):
            for t in range(0, 6):
                for z in range(0, 6):
                    if p + t == 0:
                        continue
                    B = u + p - d - e
                    minB = 3*p + t + z + (1 if u == 6 else 0)
                    if B < minB:
                        continue
                    S = u + p + e
                    # neighbour degrees: d numbers in [1,Delta], at most one 1, sum S
                    ok = False
                    for s in itertools.product(range(1, Delta+1), repeat=d):
                        if sum(s) == S and sum(1 for x in s if x == 1) <= 1:
                            ok = True; break
                    if ok:
                        res.append((e, p, t, z))
    return res

def run_case(u, d, e, p, t, z, mode):
    Delta = d if d == 4 else 3
    cnt = 0; checked = 0; fails = []
    t0 = time.time()
    for adj, mask, budget, info in enumerate_case(u, d, e, p, t, z, mode):
        cnt += 1
        stub = info[2] if mode in ('u6res','u6bad') else None
        if not claims_ok(adj, Delta, stub):
            continue
        checked += 1
        solver = Iota(adj)
        if not solver.le(mask, budget):
            fails.append(info)
            if len(fails) <= 3:
                print('  FAIL', info, 'budget', budget, 'n', len(adj))
    print(f'u{u} d{d} e{e} p{p} t{t} z{z} {mode}: enum={cnt} claims_ok={checked} '
          f'fails={len(fails)} time={time.time()-t0:.1f}s', flush=True)
    return cnt, checked, len(fails)

def selftest():
    def graph(n, edges):
        adj = [0]*n
        for a, b in edges:
            adj[a] |= 1 << b; adj[b] |= 1 << a
        return adj
    def check(name, adj, k, expect):
        got = Iota(adj).le((1 << len(adj)) - 1, k)
        print(name, 'iota<=', k, got, 'expected', expect)
        assert got == expect
    check('C12', graph(12, [(i, (i+1) % 12) for i in range(12)]), 1, False)
    check('C12', graph(12, [(i, (i+1) % 12) for i in range(12)]), 2, True)
    check('C13', graph(13, [(i, (i+1) % 13) for i in range(13)]), 2, True)
    check('P9', graph(9, [(i, i+1) for i in range(8)]), 0, False)
    check('P20', graph(20, [(i, i+1) for i in range(19)]), 1, False)
    check('P20', graph(20, [(i, i+1) for i in range(19)]), 2, True)
    # hub adjacent to middles of two P9s: D={hub} works, no P9 vertex does
    edges = [(i, i+1) for i in range(8)] + [(9+i, 10+i) for i in range(8)]
    edges += [(18, 4), (18, 13)]
    check('hub', graph(19, edges), 1, True)
    # L1: tight13 minus non-leaf vertex has iota<=1
    for kind in ('C13', 'C12+'):
        n, ed, _ = TEMPLATES[kind]
        adj = graph(n, ed)
        deg = [bin(a).count('1') for a in adj]
        for x in range(n):
            if deg[x] == 1:
                continue
            mask = ((1 << n) - 1) & ~(1 << x)
            assert Iota(adj).le(mask, 1), (kind, x)
        print('L1', kind, 'ok')

if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'u7small'
    if which == 'selftest':
        selftest(); sys.exit(0)
    total = [0, 0, 0]
    if which == 'list':
        for u in (7, 6):
            for d in (3, 4):
                print(u, d, tuples_for(u, d))
    elif which == 'u7small':
        for d in (3, 4):
            for (e, p, t, z) in tuples_for(7, d):
                if p + t > 2:
                    continue
                r = run_case(7, d, e, p, t, z, 'u7')
                total = [total[i]+r[i] for i in range(3)]
        print('TOTAL', total)
    elif which == 'u7big':
        for d in (3, 4):
            for (e, p, t, z) in tuples_for(7, d):
                if p + t <= 2:
                    continue
                r = run_case(7, d, e, p, t, z, 'u7')
                total = [total[i]+r[i] for i in range(3)]
        print('TOTAL', total)
    elif which == 'u6':
        for d in (3, 4):
            for (e, p, t, z) in tuples_for(6, d):
                r = run_case(6, d, e, p, t, z, 'u6b0')
                total = [total[i]+r[i] for i in range(3)]
                # residual/bad modes cover the b_H=1 subcase
                if True:
                    r = run_case(6, d, e, p, t, z, 'u6res')
                    total = [total[i]+r[i] for i in range(3)]
                    r = run_case(6, d, e, p, t, z, 'u6bad')
                    total = [total[i]+r[i] for i in range(3)]
        print('TOTAL', total)
