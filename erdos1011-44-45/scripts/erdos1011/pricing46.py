#!/usr/bin/env python3
"""n=46 joint certificates for Erdos #1011 residual cases s=8,9,10.

Method: Agrawal/Kitamura pricing lemma (supportSurplus_le_of_values):
surplus <= q if for every tight-union mask Rr and support J in U, J<=Rr,
some prices a,b give value(U,Rr,J,a,b) < 2(q+1), where U is the family of
nonempty independent sets of the actual residual graph R (not just the
cycle types / cardinality cap used in the n>=47 tables).  Filtering U by
R's extra edges is the joint step: e(R) maximal forces many supports out.

Price tables are read from the Agrawal repo clone at /tmp/erdos1011-agrawal
(BinomialCertificate.lean records, UniformEightFive.lean items/costs).
This script only recomputes the finite checks; it is not a Lean proof.
"""
import itertools, re, sys

AG = '/tmp/erdos1011-agrawal/results/erdos-1011-five-colour/lean/Proof/'

def w(m):
    return bin(m).count('1')

def load_binomial_prices():
    src = open(AG + 'BinomialCertificate.lean').read()
    records = {}
    for m in re.finditer(r'\|\s*(\d+),\s*(\d+)\s*=>\s*(0x[0-9a-f]+)', src):
        records[(int(m.group(1)), int(m.group(2)))] = int(m.group(3), 16)
    def prices(s, l, r, j):
        e = records[(s, l)] >> (10 * ((s + 1) * r + j))
        return e % 32, (e >> 5) % 32
    return prices

def indep_sets(s, E):
    return [m for m in range(1, 1 << s)
            if all(not (m >> i & 1 and m >> j & 1) for i, j in E)]

def pricing_bound(s, E, price_fn, optimize_above=None):
    """Return (q, worst_row): surplus <= q via pricing with U=indep(R)."""
    U = indep_sets(s, E)
    worst = 0
    for Rr in range(1 << s):
        for J in U:
            if J & Rr != J:
                continue
            def val(a, b):
                return (w(J) * (b + a * w(Rr & ~J)) + sum(
                    max(0, 2 * w(I) - (a * w(I & (Rr & ~J)) + (b if I & J else 0)))
                    for I in U if I & Rr))
            v = val(*price_fn(w(Rr), w(J)))
            if optimize_above is not None and v > optimize_above:
                v = min(val(a, b) for a in range(12) for b in range(41))
            worst = max(worst, v)
    return worst // 2, worst

def s8():
    """C5 case, e(R)=11: filtered uniform-price bound <= 33 (need 44-11)."""
    src = open(AG + 'UniformEightFive.lean').read()
    items = [int(x) for x in re.search(r'def items : List ℕ :=\s*\[(.*?)\]',
             src, re.S).group(1).replace('\n', ' ').split(',') if x.strip()]
    costs = [int(x) for x in re.search(r'def costs : Array ℕ :=\s*#\[(.*?)\]',
             src, re.S).group(1).replace('\n', ' ').split(',') if x.strip()]
    def price(r, j):
        p = costs[6 * r + j] if 6 * r + j < len(costs) else 0
        return p // 16, p % 16
    rows = []
    for r in range(256):
        for j in items:
            if j & r != j:
                continue
            a, b = price(w(r), w(j)); outside = r ^ (r & j)
            contrib = {}; total = w(j) * (b + a * w(outside))
            for i in items:
                if not i & r:
                    continue
                res = max(0, 2 * w(i) - (a * w(i & outside) + (b if i & j else 0)))
                if res:
                    contrib[i] = res; total += res
            if total >= 64:
                rows.append((total, contrib))
    cyc = [(i, (i + 1) % 5) for i in range(5)]
    possible = [(i, v) for i in range(5) for v in (5, 6, 7)] + [(5, 6), (5, 7), (6, 7)]
    worst, count = 0, 0
    for extra in itertools.combinations(possible, 6):
        E = set(tuple(sorted(e)) for e in cyc + list(extra))
        if any((a, b) in E and (a, c) in E and (b, c) in E
               for a, b, c in itertools.combinations(range(8), 3)):
            continue
        count += 1
        removed = {m for m in items
                   if any(m >> i & 1 and m >> j & 1 for i, j in extra)}
        cur = max(total - sum(v for i, v in contrib.items() if i in removed)
                  for total, contrib in rows)
        worst = max(worst, cur)
    print(f's=8 C5 e=11: {count} labelled models, worst row {worst}, '
          f'surplus <= {worst // 2}, total <= {11 + worst // 2} (allowance 44)')

def s9(prices):
    """l=5, alpha=6, e(R)=13: pricing bound <= 50 (need 63-13)."""
    pairs = [tuple(sorted((i, (i + 2) % 5))) for i in range(5)]
    cyc = [(i, (i + 1) % 5) for i in range(5)]
    worst, count = 0, 0
    for assign in itertools.product(pairs, repeat=4):
        E = list(cyc)
        for v, p in zip(range(5, 9), assign):
            E += [(i, v) for i in p]
        if max(w(m) for m in indep_sets(9, E)) < 6:
            continue
        count += 1
        q, _ = pricing_bound(9, E, lambda r, j: prices(9, 5, r, j))
        worst = max(worst, q)
    print(f's=9 l=5 alpha=6 e=13: {count} models, surplus <= {worst}, '
          f'total <= {13 + worst} (allowance 63)')

def s10(prices):
    """l=5 star branch, e(R)=19: pricing bound <= 62 (need 81-19)."""
    pairs = [tuple(sorted((i, (i + 2) % 5))) for i in range(5)]
    cyc = [(i, (i + 1) % 5) for i in range(5)]
    worst, count = 0, 0
    for center in range(5, 10):
        leaves = [v for v in range(5, 10) if v != center]
        for assign in itertools.product(pairs, repeat=5):
            amap = dict(zip(range(5, 10), assign))
            if any(set(amap[center]) & set(amap[l]) for l in leaves):
                continue
            E = list(cyc) + [(center, l) for l in leaves]
            for v, p in amap.items():
                E += [(i, v) for i in p]
            count += 1
            q, _ = pricing_bound(10, E, lambda r, j: prices(10, 7, r, j),
                                 optimize_above=125)
            worst = max(worst, q)
    print(f's=10 l=5 star e=19: {count} models, surplus <= {worst}, '
          f'total <= {19 + worst} (allowance 81)')

if __name__ == '__main__':
    prices = load_binomial_prices()
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', '8'):
        s8()
    if which in ('all', '9'):
        s9(prices)
    if which in ('all', '10'):
        s10(prices)
