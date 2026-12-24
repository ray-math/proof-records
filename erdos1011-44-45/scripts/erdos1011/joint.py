#!/usr/bin/env python3
"""Joint upper-bound ILP for Erdos #1011 residual cases.

Abstraction (from Agrawal/Kitamura reduction, see notes/erdos1011.md):
counterexample -> extremal edge uv, residual R (|R|=s, triangle-free,
non-bipartite), support families A,B = distinct nonempty residual
neighbourhoods on the two sides.  Edge count = a*b + e(R) + surplus,
a+b = n-s, |A| <= a-1, |B| <= b-1, surplus <= min(weight A, weight B)
under DegreeCompatible.  Rainbow: every proper 3-colouring of R has a
support on each side meeting all three colours.

We maximise e(R) + t, t <= weight A, t <= weight B, over all triangle-free
non-bipartite R and families A,B of independent sets satisfying
DegreeCompatible + rainbow + size caps.  This is a relaxation of the real
configuration, so its optimum is a valid upper bound for e(R)+surplus.
"""
import itertools, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def solve(s, capA, capB, time_limit=300, rainbow=True):
    edges = [(i, j) for i in range(s) for j in range(i + 1, s)]
    eidx = {e: k for k, e in enumerate(edges)}
    subsets = [frozenset(c) for r in range(1, s + 1)
               for c in itertools.combinations(range(s), r)]
    sidx = {I: k for k, I in enumerate(subsets)}
    E, S = len(edges), len(subsets)
    # vars: r[E], x[S], y[S], t
    N = E + 2 * S + 1
    T = N - 1
    rows, lo, hi = [], [], []
    def add(coefs, l, u):
        rows.append(coefs); lo.append(l); hi.append(u)
    # triangle-free
    for a, b, c in itertools.combinations(range(s), 3):
        add({eidx[(a, b)]: 1, eidx[(a, c)]: 1, eidx[(b, c)]: 1}, -np.inf, 2)
    # non-bipartite: every 2-colouring has a monochromatic edge
    for mask in range(1 << (s - 1)):
        col = [0] + [(mask >> (i - 1)) & 1 for i in range(1, s)]
        add({eidx[e]: 1 for e in edges if col[e[0]] == col[e[1]]}, 1, np.inf)
    # supports independent
    for I in subsets:
        for a, b in itertools.combinations(sorted(I), 2):
            add({E + sidx[I]: 1, eidx[(a, b)]: 1}, -np.inf, 1)
            add({E + S + sidx[I]: 1, eidx[(a, b)]: 1}, -np.inf, 1)
    # DegreeCompatible
    inter = {I: [J for J in subsets if I & J] for I in subsets}
    for I in subsets:
        add({**{E + sidx[I]: len(I)},
             **{E + S + sidx[J]: -1 for J in inter[I]}}, -np.inf, 0)
        add({**{E + S + sidx[I]: len(I)},
             **{E + sidx[J]: -1 for J in inter[I]}}, -np.inf, 0)
    # family size caps
    add({E + k: 1 for k in range(S)}, -np.inf, capA)
    add({E + S + k: 1 for k in range(S)}, -np.inf, capB)
    # rainbow
    if rainbow:
        for col in itertools.product(range(3), repeat=s):
            mono = [eidx[e] for e in edges if col[e[0]] == col[e[1]]]
            rain = [sidx[J] for J in subsets
                    if len({col[v] for v in J}) == 3]
            add({**{k: 1 for k in mono},
                 **{E + S + k: 1 for k in rain}}, 1, np.inf)
            add({**{k: 1 for k in mono},
                 **{E + k: 1 for k in rain}}, 1, np.inf)
    # t <= weights
    add({T: 1, **{E + sidx[I]: -len(I) for I in subsets}}, -np.inf, 0)
    add({T: 1, **{E + S + sidx[I]: -len(I) for I in subsets}}, -np.inf, 0)
    A = lil_matrix((len(rows), N), dtype=float)
    for i, coefs in enumerate(rows):
        for k, v in coefs.items():
            A[i, k] = v
    c = np.zeros(N); c[:E] = -1; c[T] = -1  # maximise e(R)+t
    integrality = np.ones(N)
    bounds = Bounds(np.zeros(N), np.concatenate([np.ones(N - 1), [10 * s]]))
    t0 = time.time()
    res = milp(c, integrality=integrality, bounds=bounds,
               constraints=LinearConstraint(A.tocsr(), lo, hi),
               options={'time_limit': time_limit, 'mip_rel_gap': 0.0})
    dt = time.time() - t0
    if res.x is None:
        print(f"s={s} caps=({capA},{capB}) status={res.status} {res.message} {dt:.1f}s")
        return None
    x = res.x
    eR = round(sum(x[:E])); t = x[T]
    WA = sum(len(I) * x[E + sidx[I]] for I in subsets)
    WB = sum(len(I) * x[E + S + sidx[I]] for I in subsets)
    print(f"s={s} caps=({capA},{capB}) e(R)+t={-res.fun:.3f} e(R)={eR} "
          f"t={t:.2f} WA={WA:.1f} WB={WB:.1f} "
          f"|A|={round(sum(x[E:E+S]))} |B|={round(sum(x[E+S:E+2*S]))} "
          f"gap={getattr(res,'mip_gap',None)} dual={getattr(res,'mip_dual_bound',None)} {dt:.1f}s")
    Redges = [edges[k] for k in range(E) if x[k] > 0.5]
    famA = [sorted(I) for I in subsets if x[E + sidx[I]] > 0.5]
    famB = [sorted(I) for I in subsets if x[E + S + sidx[I]] > 0.5]
    print("  R edges:", Redges)
    print("  A:", famA)
    print("  B:", famB)
    return -res.fun

if __name__ == '__main__':
    s = int(sys.argv[1]); capA = int(sys.argv[2]); capB = int(sys.argv[3])
    tl = int(sys.argv[4]) if len(sys.argv) > 4 else 300
    solve(s, capA, capB, tl)
