#!/usr/bin/env python3
"""
Charge Lemma finite check for generalized (defect) base pieces, m <= 20.

Shape families (see README.md for the classification proof):
  path   : core path q, leaf multiplicity <=2 at endpoints, <=1 internal
           (q=1: <=3, the star)
  cycle  : core cycle q>=3, leaf multiplicity <=1
  cap1   : triangle cap at core-path endpoint 0 (cap vertices a,b joined
           to w=0 and to each other), leaves <=1 internal, <=2 far end
  cap2   : triangle caps at both core-path endpoints, leaves <=1 internal
  diamond: K4 minus an edge (saturated e_int=2 piece, m=5)

Only shapes with Delta<=3 and r_P(w)<=5 at every degree-3 vertex w are
kept (base-piece condition: r_P=6 would be an internal branch removed
by the cascade, r_P>=7 is impossible).  Shapes with s'<0 are dropped
(induction hypothesis T, except C12 which is handled separately);
s'=0 shapes are reported separately (tight/C12, handled in cap Sec.3).

Token model (superset of actual stub configurations).  mu(x) = number
of stub tokens at attachment point x (deg_P(x)<=2).  Constraints:
  * mu(x) <= 3-deg_P(x)                                   (Delta(G)<=3)
  * deg_P(w)=3: sum_{u~w} mu(u) <= 6-r_P(w)               (r_G(w)<=6)
  * deg_P(x)=2, mu(x)=1:
        sum_{u~x} mu(u) <= 4-deg_P(a)-deg_P(b)+[a~b]
    where a,b are the P-neighbours of x (r_G(x)<=6, stub origin
    degree>=2, origin adjacent to no other piece vertex).
X = prescribed point set of chosen items; mu(x)>=1 for x in X.
Blocked tokens at x are at most mu(x)-1_{x in X}.

For each coverable X we compute, by DP over core charge groups,
  d_max  = max blocked tokens,
  I_max  = max blocked tokens at incompatible points
           (y with X+{y} not coverable by an optimal isolating set),
  d_out  = min over optimal D covering X of
           max blocked tokens outside N[D],
and t = min support size of a blocked item (1,2,3; all point
subsets allowed, a superset).  Then
  B(X) <= min(d_out, floor(d_max/t),
              I_max + floor((d_max-I_max)/2))
must be <= 3|X| + s'.  X with 3|X|+s' >= d_bound (a crude token
bound) are skipped as trivial.
"""
import itertools, sys, math
from multiprocessing import Pool

BIG = 10 ** 9

# ---------------------------------------------------------------- shapes

def canonical_path(mult):
    return tuple(mult) <= tuple(reversed(mult))

def canonical_cycle(mult):
    q = len(mult); t = tuple(mult)
    for r in range(q):
        if tuple(mult[(i + r) % q] for i in range(q)) < t: return False
        if tuple(mult[(r - i) % q] for i in range(q)) < t: return False
    return True

def mult_assignments(caps, ell):
    # tuples mult[i]<=caps[i], sum=ell
    n = len(caps)
    def rec(i, rem, cur):
        if i == n:
            if rem == 0: yield tuple(cur)
            return
        rest = sum(caps[i+1:])
        for c in range(min(caps[i], rem) + 1):
            if rem - c > rest: continue
            cur.append(c); yield from rec(i + 1, rem - c, cur); cur.pop()
    yield from rec(0, ell, [])

def gen_shapes(mmax=20):
    shapes = []
    # path
    for q in range(1, mmax + 2):
        caps = [3] if q == 1 else [2] + [1] * (q - 2) + [2] if q >= 2 else []
        for ell in range(0, mmax + 2):
            m = q - 1 + ell
            if m > mmax or m < 1: continue
            for mult in mult_assignments(caps, ell):
                if not canonical_path(mult): continue
                shapes.append(('path', q, mult))
    # cycle
    for q in range(3, mmax + 1):
        for ell in range(0, mmax - q + 1):
            for mult in mult_assignments([1] * q, ell):
                if not canonical_cycle(mult): continue
                shapes.append(('cycle', q, mult))
    # cap1: cap at endpoint 0
    for q in range(2, mmax):
        caps = [0] + [1] * (q - 2) + [2]
        for ell in range(0, mmax + 1):
            m = q + 2 + ell
            if m > mmax: continue
            for mult in mult_assignments(caps, ell):
                shapes.append(('cap1', q, mult))
    # cap2
    for q in range(3, mmax):
        caps = [0] + [1] * (q - 2) + [0]
        for ell in range(0, mmax + 1):
            m = q + 5 + ell
            if m > mmax: continue
            for mult in mult_assignments(caps, ell):
                if not canonical_path(mult): continue
                shapes.append(('cap2', q, mult))
    shapes.append(('diamond', 2, (0, 0)))
    return shapes

def build(shape):
    """Return dict with graph, core centres, charge groups, points."""
    fam, q, mult = shape
    adj = {}
    def add(a, b):
        adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    for i in range(q): adj.setdefault(i, set())
    if fam == 'cycle':
        for i in range(q): add(i, (i + 1) % q)
    else:
        for i in range(q - 1): add(i, i + 1)
    nxt = q
    leafv = {}
    for i, c in enumerate(mult):
        for j in range(c):
            adj[nxt] = set(); add(i, nxt); leafv[(i, j)] = nxt; nxt += 1
    capverts = []
    if fam in ('cap1', 'cap2'):
        ends = [0] if fam == 'cap1' else [0, q - 1]
        for w in ends:
            a, b = nxt, nxt + 1; nxt += 2
            adj[a] = set(); adj[b] = set()
            add(w, a); add(w, b); add(a, b)
            capverts.append((w, a, b))
    if fam == 'diamond':
        # core centres 0,1 joined; points 2,3 joined to both
        adj[2] = set(); adj[3] = set()
        add(0, 2); add(1, 2); add(0, 3); add(1, 3)
    deg = {v: len(adj[v]) for v in adj}
    m = sum(deg.values()) // 2
    # r_P(w) for degree-3 w: edges incident to N[w]
    rP = {}
    for w in adj:
        if deg[w] == 3:
            S = {w} | adj[w]
            rP[w] = sum(1 for a in adj for b in adj[a] if a < b and (a in S or b in S))
    points = [v for v in adj if deg[v] <= 2]
    # charge groups: group i = points charged to core vertex i
    groups = [[] for _ in range(q)]
    for v in points:
        if v < q:
            groups[v].append(v)
        elif v in leafv.values():
            pass
        else:
            pass
    for (i, j), v in leafv.items():
        groups[i].append(v)
    for (w, a, b) in capverts:
        groups[w].extend([a, b])
    if fam == 'diamond':
        groups = [[2], [3]]
    assert sorted(v for g in groups for v in g) == sorted(points), (shape, groups, points)
    return dict(fam=fam, q=q, mult=mult, adj=adj, deg=deg, m=m, rP=rP,
                points=points, groups=groups, capverts=capverts)

def token_bound(S):
    fam, q = S['fam'], S['q']
    if fam == 'cycle': return q // 2
    if fam == 'diamond': return 2
    if q < 6: return 8
    base = 6 + math.ceil((q - 6) / 2)
    if fam == 'cap1': base -= 1
    if fam == 'cap2': base -= 2
    return base

# ------------------------------------------------- iota via segment rule

def seg_ok(S, l, r):
    """Residual core segment l..r (path-like families): longest path<=8?"""
    fam, q, mult = S['fam'], S['q'], S['mult']
    s = r - l + 1
    if s <= 0: return True
    left = (2 if fam in ('cap1', 'cap2') else (1 if mult[0] > 0 else 0)) if l == 0 \
        else (1 if mult[l] > 0 else 0)
    right = (2 if fam == 'cap2' else (1 if mult[q-1] > 0 else 0)) if r == q - 1 \
        else (1 if mult[r] > 0 else 0)
    return s + left + right <= 8

def residual_ok(S, D):
    fam, q, mult = S['fam'], S['q'], S['mult']
    D = set(D)
    if fam == 'diamond':
        return True  # longest path 4; one centre always isolates, D empty too
    if fam == 'cycle':
        if not D:
            ell = sum(mult)
            if ell == 0: return q <= 8
            adj_leaves = any(mult[i] and mult[(i+1) % q] for i in range(q))
            return q + (2 if adj_leaves else 1) <= 8
        covered = [False] * q
        for d in D:
            for i in (d - 1, d, d + 1): covered[i % q] = True
        if all(covered): return True
        start = next(i for i in range(q) if covered[i])
        cur = []
        for k in range(1, q + 1):
            i = (start + k) % q
            if covered[i]:
                if cur:
                    if len(cur) + (1 if mult[cur[0]] else 0) + (1 if mult[cur[-1]] else 0) > 8:
                        return False
                    cur = []
            else:
                cur.append(i)
        return True
    # path-like
    covered = [False] * q
    for d in D:
        covered[d] = True
        if d > 0: covered[d-1] = True
        if d < q - 1: covered[d+1] = True
    i = 0
    while i < q:
        if covered[i]:
            i += 1; continue
        j = i
        while j + 1 < q and not covered[j+1]: j += 1
        if not seg_ok(S, i, j): return False
        i = j + 1
    return True

def iota_and_optD(S):
    q = S['q']
    for k in range(0, 4):
        opt = [D for D in itertools.combinations(range(q), k) if residual_ok(S, D)]
        if opt: return k, opt
    return None, []

# ------------------------------------------------------------ token DP

def constraints(S):
    """Linear constraints sum coeff*mu <= bound, each with centre group.
    mu indexed by point vertex id."""
    adj, deg, rP = S['adj'], S['deg'], S['rP']
    group_of = {}
    for gi, g in enumerate(S['groups']):
        for v in g: group_of[v] = gi
    # centre group of a core/cap vertex
    def centre_group(w):
        if w < S['q']: return w
        for (ww, a, b) in S['capverts']:
            if w in (a, b): return ww
        return group_of.get(w, 0)
    cons = []  # (centre_group, coeffs dict point->coeff, bound)
    for w in adj:
        if deg[w] == 3:
            coeffs = {u: 1 for u in adj[w] if deg[u] <= 2}
            cons.append((centre_group(w), coeffs, 6 - rP[w]))
    for x in S['points']:
        if deg[x] == 2:
            a, b = sorted(adj[x])
            bound = 4 - deg[a] - deg[b] + (1 if b in adj[a] else 0)
            coeffs = {u: 1 for u in adj[x] if deg[u] <= 2}
            coeffs[x] = coeffs.get(x, 0) + 10
            cons.append((group_of[x], coeffs, bound + 10))
    return cons, group_of

def group_configs(S):
    """All mu assignments per charge group (tuples aligned with group)."""
    deg = S['deg']
    out = []
    for g in S['groups']:
        caps = [3 - deg[v] for v in g]
        cfgs = []
        for mus in itertools.product(*[range(c + 1) for c in caps]) if caps else [()]:
            cfgs.append(mus)
        out.append(cfgs)
    return out

class ShapeDP:
    def __init__(self, S):
        self.S = S
        self.cons, self.group_of = constraints(S)
        self.cfgs = group_configs(S)
        self.q = len(S['groups'])
        self.cycle = (S['fam'] == 'cycle')
        # constraints by centre group
        self.cons_at = [[] for _ in range(self.q)]
        for cg, coeffs, bound in self.cons:
            self.cons_at[cg].append((coeffs, bound))
        # mu lookup: cfg_mu[gi][cfg_idx] = dict point->mu
        self.cfg_mu = []
        for gi, g in enumerate(S['groups']):
            self.cfg_mu.append([dict(zip(g, mus)) for mus in self.cfgs[gi]])

    def centre_ok(self, centre, cfg_by_group):
        """Check constraints centred at `centre`; cfg_by_group maps
        group index -> cfg index for all groups in scope."""
        for coeffs, bound in self.cons_at[centre]:
            tot = 0
            for p, c in coeffs.items():
                gi = self.group_of[p]
                if gi not in cfg_by_group:
                    return True  # scope not fully assigned; checked later
                tot += c * self.cfg_mu[gi][cfg_by_group[gi]].get(p, 0)
            if tot > bound: return False
        return True

    def max_weight(self, weight, xset):
        """weight: dict point->0/1.  Maximise sum_p weight[p]*(mu(p)-1_X(p))
        subject to token constraints and mu>=1 on X.  -BIG if infeasible
        (should not happen: X itself comes from a feasible packing, but
        our superset model always admits mu=1_X? -- not necessarily;
        then return -BIG and caller treats ub as 0... see README)."""
        q = self.q
        # per-group config weights / validity
        gw = []
        for gi, g in enumerate(self.S['groups']):
            lst = []
            for ci, mus in enumerate(self.cfgs[gi]):
                ok = True; w = 0
                for v, mu in zip(g, mus):
                    if v in xset and mu < 1: ok = False; break
                    w += weight.get(v, 0) * (mu - (1 if v in xset else 0))
                lst.append(w if ok else None)
            gw.append(lst)
        if q <= 2 or (self.cycle and q <= 3):
            best = -BIG
            for combo in itertools.product(*[range(len(c)) for c in self.cfgs]):
                if any(gw[gi][combo[gi]] is None for gi in range(q)): continue
                cbg = {gi: combo[gi] for gi in range(q)}
                if all(self.centre_ok(c, cbg) for c in range(q)):
                    best = max(best, sum(gw[gi][combo[gi]] for gi in range(q)))
            return best
        if not self.cycle:
            # DP state: (cfg[i-1], cfg[i]) -> value, i = last assigned
            dp = {}
            for c0 in range(len(self.cfgs[0])):
                if gw[0][c0] is None: continue
                for c1 in range(len(self.cfgs[1])):
                    if gw[1][c1] is None: continue
                    if not self.centre_ok(0, {0: c0, 1: c1}): continue
                    dp[(c0, c1)] = gw[0][c0] + gw[1][c1]
            for i in range(2, q):
                ndp = {}
                for (cp, cc), val in dp.items():
                    for cn in range(len(self.cfgs[i])):
                        if gw[i][cn] is None: continue
                        if not self.centre_ok(i - 1, {i-2: cp, i-1: cc, i: cn}):
                            continue
                        key = (cc, cn); nv = val + gw[i][cn]
                        if nv > ndp.get(key, -BIG): ndp[key] = nv
                dp = ndp
                if not dp: return -BIG
            best = -BIG
            for (cp, cc), val in dp.items():
                if self.centre_ok(q - 1, {q-2: cp, q-1: cc}):
                    best = max(best, val)
            return best
        else:
            best = -BIG
            for c0 in range(len(self.cfgs[0])):
                if gw[0][c0] is None: continue
                for c1 in range(len(self.cfgs[1])):
                    if gw[1][c1] is None: continue
                    dp = {(c0, c1): gw[0][c0] + gw[1][c1]}
                    for i in range(2, q):
                        ndp = {}
                        for (cp, cc), val in dp.items():
                            for cn in range(len(self.cfgs[i])):
                                if gw[i][cn] is None: continue
                                if not self.centre_ok(i - 1, {i-2: cp, i-1: cc, i: cn}):
                                    continue
                                key = (cc, cn); nv = val + gw[i][cn]
                                if nv > ndp.get(key, -BIG): ndp[key] = nv
                        dp = ndp
                        if not dp: break
                    for (cp, cc), val in dp.items():
                        cbg = {q-2: cp, q-1: cc, 0: c0, 1: c1}
                        if self.centre_ok(q - 1, cbg) and self.centre_ok(0, cbg) \
                           and self.centre_ok(1, {0: c0, 1: c1, 2: None} if False else cbg):
                            # centre 1 scope groups 0,1,2: checked in DP
                            # transition at i=2 unless q==3 (brute above)
                            best = max(best, val)
            return best

# ------------------------------------------------------------ per shape

def check_shape(shape):
    S = build(shape)
    fam, q, mult, m = S['fam'], S['q'], S['mult'], S['m']
    if any(d > 3 for d in S['deg'].values()):
        return ('skip-deg', shape, [])
    if any(r > 5 for r in S['rP'].values()):
        return ('skip-branch', shape, [])
    iota, optD = iota_and_optD(S)
    if iota is None:
        return ('skip-iota', shape, [])
    sp = 2 * m - 13 * iota + (2 if fam == 'cycle' and q == 12 and sum(mult) == 0 else 0)
    if sp < 0:
        return ('skip-negsp', shape, [(m, iota, sp)])
    if sp == 0:
        return ('tight0', shape, [(m, iota, sp)])
    if m == 1:
        # Special piece (like m=0): feasibility allows at most one
        # chosen item touching it, so a blocked item charged here has
        # L_p>=1 and B_p<=d_max<=4<=3*L_p+s'=5.  Verify d_max<=4.
        dp = ShapeDP(S)
        dmax = dp.max_weight({p: 1 for p in S['points']}, frozenset())
        assert dmax <= 4, (shape, dmax)
        return ('special-m1', shape, [(m, iota, sp, dmax)])
    dbound = token_bound(S)
    if sp >= dbound:
        return ('trivial', shape, [])
    points = S['points']
    pidx = {p: i for i, p in enumerate(points)}
    adj = S['adj']
    covers = []
    for D in optD:
        Dset = set(D); mask = 0
        for p in points:
            if p in Dset or any(p in adj[d] for d in Dset):
                mask |= 1 << pidx[p]
        covers.append((D, mask))
    cover_masks = [mask for _, mask in covers]
    cache = {}
    def coverable(mask):
        if mask not in cache:
            cache[mask] = any(mask & ~cm == 0 for cm in cover_masks)
        return cache[mask]
    rmax = 0
    while sp + 3 * (rmax + 1) < dbound:
        rmax += 1
    rmax = min(rmax, 5)
    # coverable X subsets, size<=rmax, from cover masks
    xsets = {frozenset()}
    for cm in cover_masks:
        cov_points = [points[i] for i in range(len(points)) if cm >> i & 1]
        for r in range(1, rmax + 1):
            for X in itertools.combinations(cov_points, r):
                xsets.add(frozenset(X))
    dp = ShapeDP(S)
    failures = []
    for X in xsets:
        xmask = 0
        for p in X: xmask |= 1 << pidx[p]
        if not coverable(xmask): continue
        budget = 3 * len(X) + sp
        pool = [p for p in points if p not in X]
        incompat = [p for p in pool if not coverable(xmask | (1 << pidx[p]))]
        if incompat:
            t = 1
        else:
            t = 99
            for Y in itertools.combinations(pool, 2):
                if not coverable(xmask | (1 << pidx[Y[0]]) | (1 << pidx[Y[1]])):
                    t = 2; break
            if t == 99:
                for Y in itertools.combinations(pool, 3):
                    mm = xmask
                    for p in Y: mm |= 1 << pidx[p]
                    if not coverable(mm):
                        t = 3; break
        if t == 99:
            continue  # no blocked item possible
        w_all = {p: 1 for p in points}
        dmax = dp.max_weight(w_all, X)
        if dmax < 0:
            # X not realisable in token model: then no actual packing
            # has this X (model is a superset), B(X) vacuous.
            continue
        ub = dmax // t
        if ub <= budget:
            continue
        # I_max term
        incompat_set = set(incompat)
        w_i = {p: (1 if p in incompat_set else 0) for p in points}
        imax = dp.max_weight(w_i, X)
        if imax >= 0:
            ub = min(ub, imax + (dmax - imax) // 2)
        if ub <= budget:
            continue
        # d_out term
        dout = BIG
        for D, cm in covers:
            if xmask & ~cm: continue
            Dset = set(D)
            w_o = {}
            for p in points:
                inside = p in Dset or any(p in adj[d] for d in Dset)
                w_o[p] = 0 if inside else 1
            val = dp.max_weight(w_o, X)
            if val >= 0:
                dout = min(dout, val)
        ub = min(ub, dout)
        if ub > budget:
            failures.append((ub - budget, fam, q, mult, m, iota, sp,
                             tuple(sorted(X)), t, dmax, imax, dout, ub, budget))
    return ('checked', shape, failures)

def main():
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    shapes = gen_shapes(mmax)
    print('shapes generated', len(shapes), flush=True)
    counts = {}
    failures = []
    tight0 = []
    checked_shapes = []
    fam_counts = {}
    with Pool(4) as pool:
        for status, shape, extra in pool.imap_unordered(check_shape, shapes, chunksize=64):
            counts[status] = counts.get(status, 0) + 1
            fam_counts[(shape[0], status)] = fam_counts.get((shape[0], status), 0) + 1
            if status == 'checked':
                failures.extend(extra)
                checked_shapes.append(shape)
            elif status == 'tight0':
                tight0.append((shape, extra))
            elif status == 'skip-negsp':
                print('NEGSP', shape, extra)
    print('counts', counts)
    print('by family/status', sorted(fam_counts.items()))
    print('checked shapes', sorted(checked_shapes))
    print('tight0 shapes', sorted(tight0))
    print('ub failures', len(failures))
    failures.sort(reverse=True)
    for f in failures[:60]:
        print(f)

if __name__ == '__main__':
    main()
