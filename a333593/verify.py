from math import comb

def vp(x, p):
    if x == 0:
        return 999
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c

def S(A, b, n):
    return sum(comb(b * n, k) ** 2 for k in range(A * n + 1))

def T(A, b, n):
    return sum(((-1) ** (n + k)) * comb(b * n, k) ** 2 for k in range(A * n + 1))

ok = True
for A, b in [(1, 3), (1, 4), (1, 5), (2, 3), (2, 5), (3, 7)]:
    for p in [5, 7, 11]:
        for m in [1, 2, 3]:
            for r in [1, 2]:
                n = m * p ** r
                n0 = m * p ** (r - 1)
                for name, f in [("S", S), ("T", T)]:
                    v = vp(f(A, b, n) - f(A, b, n0), p)
                    if v < 3 * r:
                        ok = False
                        print("FAIL", name, A, b, p, m, r, v)
print("all ok" if ok else "failures above")
