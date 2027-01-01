"""Finite obligations of the 85-uniform construction in notes/017-construction.md.

Standard Python 3, no solver or input files. Parikh vectors are integer tuples.
"""
from itertools import product

ABC = "abcd"
K = ("abcacdcbcdcadcdbdabacabadbabcbdbcbacbcdcacbabdabacadcbcdcacdbcbacbcdcacdcbdcdadbdcbca")
LEFT = "cd" + K[2:]
RIGHT = K[:-3] + "dbd"
SIZE = 85
WEIGHT = (-701, -531, 4059, -2316)
MOD = 43435


def rotate(word, letter):
    i = ABC.index(letter)
    return word.translate(str.maketrans(ABC, ABC[i:] + ABC[:i]))


def parikh(word):
    return tuple(word.count(a) for a in ABC)


def plus(x, y):
    return tuple(a + b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a - b for a, b in zip(x, y))


def residue(x):
    return sum(a * b for a, b in zip(x, WEIGHT)) % MOD


def no_square(word):
    p = [parikh(word[:i]) for i in range(len(word) + 1)]
    for mid in range(1, len(word)):
        for h in range(1, min(mid, len(word) - mid) + 1):
            if plus(p[mid-h], p[mid+h]) == plus(p[mid], p[mid]):
                raise ValueError(("square", word, mid, h))


def witness(word, gap, letter):
    s = word[:gap] + letter + word[gap:]
    for h in range(1, len(s) // 2 + 1):
        for i in range(max(0, gap + 1 - 2*h), min(gap, len(s) - 2*h) + 1):
            if sorted(s[i:i+h]) == sorted(s[i+h:i+2*h]):
                return h
    raise ValueError(("free gap", word, gap, letter))


def local():
    pairs = checks = longest = 0
    for f, g in product((LEFT, K), (K, RIGHT)):
        for x, y in product(ABC, repeat=2):
            if x == y:
                continue
            pair = rotate(f, x) + rotate(g, y)
            no_square(pair)
            pairs += 1
            start = 0 if f == LEFT else 1
            stop = len(pair) + 1 if g == RIGHT else SIZE + 1
            for gap in range(start, stop):
                for a in ABC:
                    longest = max(longest, witness(pair, gap, a))
                    checks += 1
    if longest > 7:
        raise ValueError("insertion witness exceeds claimed bound")
    print("square-free pairs", pairs)
    print("blocked insertions", checks, "max half-length", longest)


def lift():
    if not all(len(w) == SIZE and set(w) == set(ABC) for w in [K, LEFT, RIGHT]):
        raise ValueError("malformed block")
    # Each possible cut has two choices for its rounded contribution.
    columns = [parikh(rotate(K, c)) for c in ABC]
    if any(map(residue, columns)):
        raise ValueError("residue fails to annihilate a column")
    # Check injectivity by exhibiting a left inverse scaled by MOD.
    for i in range(4):
        row = WEIGHT[-i:] + WEIGHT[:-i]
        for j, col in enumerate(columns):
            if sum(x*y for x, y in zip(row, col)) != MOD * (i == j):
                raise ValueError("bad inverse")
    cuts = set()
    for c, column in zip(ABC, columns):
        for form in (LEFT, K, RIGHT):
            word = rotate(form, c)
            delta = minus(column, parikh(word)) if form == LEFT else parikh("")
            for i in range(SIZE + 1):
                cuts.add((plus(delta, parikh(word[:i])), column))
    check_triples(cuts, cuts, cuts)


def check_triples(first, middle, last, key=residue):
    buckets = {}
    for p, u in last:
        buckets.setdefault(key(p), []).append((p, u))
    tested = 0
    zero = parikh("")
    for a, u in first:
        for b, v in middle:
            target = minus(plus(b, b), a)
            for c, w in buckets.get(key(target), ()):
                rhs = minus(target, c)
                if not any(minus(minus(plus(y, y), x), z) == rhs
                           for x, y, z in product((zero, u), (zero, v), (zero, w))):
                    raise ValueError(("unroundable", a, b, c, u, v, w))
                tested += 1
    print("cut types", tuple(map(len, (first, middle, last))), "compatible triples", tested)


if __name__ == "__main__":
    lift()
    local()
