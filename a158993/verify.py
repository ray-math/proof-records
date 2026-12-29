# Independent verification for A158993 completeness.
# 1) Radical search reimplemented via DFS over prime sets with budget checks.
# 2) Enumeration with phi computed as n*prod(1-1/p) over radical primes.
# 3) Brute force over all m <= 3_000_000 directly from the definition.
from fractions import Fraction
from math import prod, gcd

def is_prime(n):
    if n < 2: return False
    i = 2
    while i*i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def factorize(n):
    f = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1 if d == 2 else 2
    if n > 1: f[n] = 1
    return f

def denom_ok(r):
    fr = Fraction(1, 1)
    for q in r: fr *= Fraction(q, q-1)
    return 504 % fr.denominator == 0

def budgets_ok(r):
    # monotone in r: sum v2(q-1)<=4, v3<=3, v7<=2, v_l<=1 for l>7
    s = {2:0, 3:0, 7:0}; other = {}
    for q in r:
        if q == 2: continue
        for l, e in factorize(q-1).items():
            if l in s: s[l] += e
            else: other[l] = other.get(l, 0) + e
    return s[2] <= 4 and s[3] <= 3 and s[7] <= 2 and all(v <= 1 for v in other.values())

radicals = set()
def dfs(r):
    r = tuple(sorted(r))
    if denom_ok(r): radicals.add(r)
    if sum(1 for q in r if q > 2) >= 4: return
    # next prime q > max(r), q > 7, rad(q-1) subset of r, budgets via denom check
    # q-1 <= 2^4*3^3*7^2*prod(l>7 in r)
    bound = 16*27*49*prod([q for q in r if q > 7], start=1)
    # enumerate d composed of primes in r with caps
    primes = list(r)
    caps = [{2:4,3:3,7:2}.get(l,1) for l in primes]
    def gen(i, d):
        if i == len(primes):
            q = d + 1
            if q > 7 and q > max(r) and is_prime(q) and budgets_ok(tuple(sorted(r+(q,)))):
                dfs(r + (q,))
            return
        val = 1
        for _ in range(caps[i]+1):
            if d*val <= bound: gen(i+1, d*val)
            val *= primes[i]
    gen(0, 1)

for base in [(2,), (2,3), (2,7), (2,3,7)]:
    dfs(base)
radicals = sorted(radicals, key=lambda r: prod(r))
print("radicals", len(radicals), [prod(r) for r in radicals])

LIMIT = 10**34
found = set(); tested = 0
for ps in radicals:
    # exponent ranges
    ranges = []
    for p in ps:
        e = 0
        while p**(e+1) < LIMIT: e += 1
        ranges.append(range(e+1))
    def rec(i, m):
        global tested
        if i == len(ps):
            tested += 1
            s = str(m)
            if '0' in s: return
            total = 0
            for ch in s:
                d = ord(ch) - 48
                if m % d: return
                n = m // d
                phi = n
                for p in ps:
                    if n % p == 0: phi = phi // p * (p-1)
                total += phi
                if total > m: return
            if total == m: found.add(m)
            return
        val = m
        for _ in ranges[i]:
            if val >= LIMIT: break
            rec(i+1, val)
            val *= ps[i]
    rec(0, 1)
print("tested", tested)
print("found", len(found), sorted(found))

# brute force small
def phi_small(n):
    r = n
    for p in factorize(n): r = r // p * (p-1)
    return r
brute = []
for m in range(1, 3_000_001):
    s = str(m)
    if '0' in s: continue
    if all(m % (ord(c)-48) == 0 for c in s) and \
       sum(phi_small(m//(ord(c)-48)) for c in s) == m:
        brute.append(m)
print("brute<=3e6", brute)
