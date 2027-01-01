#!/usr/bin/env python3
"""Certificate for: Liang-Wu path-isolation conjecture fails at k=25.

Verifies the finite lemma used in note.md:
  deleting any at most 4 vertices from GP(8,3) leaves a P_9.
GP(8,3): u_i = i, v_i = 8+i (i mod 8); edges u_i-u_{i+1}, v_i-v_{i+3},
u_i-v_i. Exhaustive over sum_{r=0}^4 C(16,r) = 2517 deletion sets.
Also checks the arithmetic 5 > 2*72/29.
"""
from fractions import Fraction
from itertools import combinations

adj = {i: set() for i in range(16)}


def add(a, b):
    adj[a].add(b)
    adj[b].add(a)


for i in range(8):
    add(i, (i + 1) % 8)        # outer cycle u_i - u_{i+1}
    add(8 + i, 8 + (i + 3) % 8)  # inner edges v_i - v_{i+3}
    add(i, 8 + i)              # spokes u_i - v_i

assert all(len(adj[v]) == 3 for v in adj)
assert sum(len(adj[v]) for v in adj) // 2 == 24


def longest_path_order(verts):
    verts = set(verts)
    best = 0

    def dfs(path, seen):
        nonlocal best
        best = max(best, len(path))
        for w in adj[path[-1]]:
            if w in verts and w not in seen:
                seen.add(w)
                path.append(w)
                dfs(path, seen)
                path.pop()
                seen.remove(w)

    for s in verts:
        dfs([s], {s})
    return best


cases = 0
worst = 99
for r in range(5):
    for D in combinations(range(16), r):
        cases += 1
        L = longest_path_order([v for v in range(16) if v not in D])
        worst = min(worst, L)
        assert L >= 9, (D, L)

assert cases == 2517
print(f"lemma verified: {cases} deletion sets, "
      f"min longest-path order in GP(8,3)-D is {worst} (>= 9)")

# Subdivided graph: m = 3*24 = 72 edges; bound at k=25 is 2m/29.
assert Fraction(2 * 72, 29) < 5
print(f"bound check: 2*72/29 = {float(Fraction(144, 29)):.6f} < 5 <= iota(G, P_25)")
print("OK")
