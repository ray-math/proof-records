"""Numerical check for A357057 boundary-ratio pattern.

Generates A356886 up to 2^18+1 directly from the definition and checks:
- b(n) against the OEIS terms and the block pattern (beta sequence),
- the multiplier formula c_j(s) used in the proof, for all j+s <= 18.
This is a sanity check only; the proof is in proof.md.
"""
from gen import gen, primes_upto

a = gen(2**18 + 1)
plist = primes_upto(500)
pidx = {p: i + 1 for i, p in enumerate(plist)}

def beta(m):
    if m in (2, 3):
        return 2
    s = 1
    while True:
        N = 4 + (s - 1) * (s + 4) // 2
        if N <= m <= N + s + 1:
            B = 2 + s * (s + 1) // 2
            return B if m == N else B + (m - N) - 1
        s += 1

oeis_b = [3,3,3,5,5,7,11,11,13,17,19,19,23,29,31,37,37,41,43,47,53,59,59,61,67,71,73,79,83,83,89]
b = [a[2**n + 1] // a[2**n - 1] for n in range(1, 19)]
assert b == oeis_b[:18], b
assert all(b[n - 1] == plist[beta(n) - 1] for n in range(2, 19))

for j in range(2, 18):
    for s in range(1, 19 - j):
        m = j + s
        t = 2**m - 2**j + 1
        c = pidx[a[t] // plist[j - 1]]
        f = 2 * j - beta(j) + 1
        expected = beta(j) + s - 1 if m <= f else m
        assert c == expected, (j, s, c, expected)

print("b(1..18) =", b)
print("beta(2..18) =", [beta(m) for m in range(2, 19)])
print("all checks passed")
