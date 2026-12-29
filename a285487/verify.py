#!/usr/bin/env python3
"""Numerical check for OEIS A285487: greedy distinct sequence with
omega(a(n-1)*a(n)) >= 5. Reports max a(n)/n over tail ranges."""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
BOUND = 4 * N + 10000

omega = bytearray(BOUND + 1)
is_comp = bytearray(BOUND + 1)
for p in range(2, BOUND + 1):
    if not is_comp[p]:
        for m in range(p, BOUND + 1, p):
            omega[m] += 1
            if m > p:
                is_comp[m] = 1

used = bytearray(BOUND + 1)
a = [0] * (N + 1)
a[1] = 1
used[1] = 1
least_unused = 2
for n in range(2, N + 1):
    prev = a[n - 1]
    # omega(prev*x) >= omega(x) and >= omega(prev); exact via prime sets:
    # omega(prev*x) = omega(prev) + #{p|x, p not | prev}; compute by
    # checking omega(x) + omega(prev) - omega(gcd) is wrong in general,
    # so use: omega(prev*x) >= 5 iff omega(x) >= 5 or omega(prev) >= 5
    # or the union reaches 5. For the scan we compute union size directly
    # for candidates with omega(x) < 5 and omega(prev) < 5.
    def union_omega(x):
        # count distinct primes dividing prev*x via trial division by
        # primes dividing x (x <= BOUND, cheap enough for small omega)
        s = set()
        for v in (prev, x):
            t = v
            d = 2
            while d * d <= t:
                if t % d == 0:
                    s.add(d)
                    while t % d == 0:
                        t //= d
                d += 1 if d == 2 else 2
            if t > 1:
                s.add(t)
        return len(s)

    x = least_unused
    while True:
        if not used[x]:
            if omega[x] >= 5 or omega[prev] >= 5 or union_omega(x) >= 5:
                break
        x += 1
    a[n] = x
    used[x] = 1
    while least_unused <= BOUND and used[least_unused]:
        least_unused += 1

print("first 20:", a[1:21])
for lo in (100, 1000, 10000, N // 2):
    if lo < N:
        m = max(a[n] / n for n in range(lo, N + 1))
        arg = max(range(lo, N + 1), key=lambda n: a[n] / n)
        print(f"max a(n)/n for n in [{lo},{N}]: {m:.4f} at n={arg}")
print("least unused after N terms:", least_unused)
