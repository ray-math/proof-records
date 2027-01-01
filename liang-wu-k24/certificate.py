#!/usr/bin/env python3
"""Certificate for: Liang-Wu path-isolation conjecture fails at k=24.

Graph G: generalized Petersen graph GP(7,2) (outer u_i = i, inner
v_i = 7+i, i mod 7; edges u_i-u_{i+1}, v_i-v_{i+2}, u_i-v_i) with
edges subdivided non-uniformly: inner edges (7,9) and (8,13) become
paths of length 6, the other 19 edges paths of length 3.
Subdivision vertices are labelled in sorted base-edge order.

Verifies exhaustively that every 4-set S leaves a P_24 in G-N[S]
(all C(62,4) = 557845 sets), so iota(G,P_24) >= 5 > 138/28, and
that S = {6,11,20,33,56} isolates P_24, so iota(G,P_24) = 5.
Deterministic, no randomness; runs in seconds.
"""
import itertools
import sys
from fractions import Fraction
from math import comb

base_edges = []
for i in range(7):
    base_edges.append((i, (i + 1) % 7))        # outer cycle
    base_edges.append((7 + i, 7 + ((i + 2) % 7)))  # inner edges
    base_edges.append((i, 7 + i))              # spokes
base_edges = sorted(set(tuple(sorted(e)) for e in base_edges))
assert len(base_edges) == 21

length = {e: 3 for e in base_edges}
length[(7, 9)] = 6    # v_0 v_2
length[(8, 13)] = 6   # v_1 v_6

adj = {}


def add(a, b):
    adj.setdefault(a, set()).add(b)
    adj.setdefault(b, set()).add(a)


nxt = 14
for e in base_edges:
    a, b = e
    prev = a
    for _ in range(length[e] - 1):
        add(prev, nxt)
        prev = nxt
        nxt += 1
    add(prev, b)

n = nxt
m = sum(len(v) for v in adj.values()) // 2
assert (n, m) == (62, 69), (n, m)
assert any(len(adj[v]) == 3 for v in adj)  # not a cycle, in particular not C_27

# connected
seen = {0}
stack = [0]
while stack:
    v = stack.pop()
    for u in adj[v]:
        if u not in seen:
            seen.add(u)
            stack.append(u)
assert len(seen) == n

adjmask = [0] * n
for v in range(n):
    for u in adj[v]:
        adjmask[v] |= 1 << u
closed = [adjmask[v] | (1 << v) for v in range(n)]
FULL = (1 << n) - 1
sys.setrecursionlimit(10000)


def has_path(allowed, target=24):
    starts = allowed
    while starts:
        lsb = starts & -starts
        s = lsb.bit_length() - 1
        starts ^= lsb
        stack = [(s, 1 << s, 1)]
        while stack:
            v, seen_mask, d = stack.pop()
            if d >= target:
                return True
            nxts = adjmask[v] & allowed & ~seen_mask
            while nxts:
                l = nxts & -nxts
                w = l.bit_length() - 1
                nxts ^= l
                stack.append((w, seen_mask | l, d + 1))
    return False


count = 0
for S in itertools.combinations(range(n), 4):
    banned = closed[S[0]] | closed[S[1]] | closed[S[2]] | closed[S[3]]
    assert has_path(FULL & ~banned), S
    count += 1
assert count == comb(62, 4) == 557845
print(f"all {count} 4-sets leave a P_24 in G-N[S]: iota(G,P_24) >= 5")

S5 = (6, 11, 20, 33, 56)
banned = 0
for v in S5:
    banned |= closed[v]
assert not has_path(FULL & ~banned)
print(f"S = {S5} isolates P_24: iota(G,P_24) = 5")

assert Fraction(2 * 69, 28) < 5
print(f"bound check: 2*69/28 = {float(Fraction(138, 28)):.6f} < 5 = iota(G,P_24)")
print("OK")
