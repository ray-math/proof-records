"""Check the exponential lower bound in notes/017-count.md (Python 3)."""
from itertools import permutations, product

from check_017 import (ABC, check_triples, minus, no_square, parikh, rotate,
                       witness)

# Keränen's multivalued substitution (2009), also listed in Eve, Appendix A.
P = "abcacdcbcdcadcdb"
U = "badacdadbdcdbdabdbcbabcbdcb"
S = "bdcdadcdbcbabcbdcbcacdcacbadabcbdcbcadbabcbabdbcdbdadbdcbca"
IMAGES = [P + x + U + y + S for x, y in product(
    ("dabc", "adbc", "abdc", "abcd"), ("cad", "acd", "adc"))]
BASE = IMAGES[0]
LEFT = [(71, "da"), (70, "dadbcbacb"), (60, "cad"), (29, "cdbda"),
        (23, "cbcdbc"), (13, "cb"), (15, "dcdbcdcac"), (7, "dcd"),
        (6, "cacdca"), (0, "abcacdb"), (0, "bcbdcadb"), (0, "cdabdadcbadb")]
RIGHT = [(90, "dbcdbd"), (90, "acdbdab"), (78, "bc"), (77, "aca"),
         (57, "adbcaba"), (49, "aba"), (47, "ca"), (41, "aca"),
         (41, "adcda"), (37, "ad"), (36, "bdbacabdacbc"), (21, "cac"),
         (25, "dacbadbd"), (15, "dcdbdcd"), (7, "bdb"), (6, "cabcbdbcb"),
         (6, "cacbdadbda")]
LS = [s + BASE[i:] for i, s in LEFT]
RS = [BASE[:109-i] + s for i, s in RIGHT]
WEIGHTS = (-5749, 3625, 2099, 682)
MODULUS = 71613


def key(x):
    return sum(a*b for a, b in zip(WEIGHTS, x)) % MODULUS


def types(words, left=False):
    result = set()
    for a in ABC:
        col = parikh(rotate(BASE, a))
        for word in words:
            w = rotate(word, a)
            for j in range(len(w) + 1):
                offset = minus(col, parikh(w[j:])) if left else parikh(w[:j])
                result.add((offset, col))
    return result


def linear_checks():
    if {len(s) for s in IMAGES} != {109} or len({parikh(s) for s in IMAGES}) != 1:
        raise ValueError("inconsistent images")
    if len({rotate(s, a) for s in IMAGES for a in ABC}) != 48:
        raise ValueError("non-injective code")
    for c, letter in enumerate(ABC):
        col = parikh(rotate(BASE, letter))
        for j in range(4):
            row = WEIGHTS[-j:] + WEIGHTS[:-j]
            if sum(x*y for x, y in zip(row, col)) != MODULUS * (c == j):
                raise ValueError("wrong matrix")
    for i, s in LEFT + RIGHT:
        if not (0 <= i <= 109 and len(s) <= 12 and set(s) <= set(ABC)):
            raise ValueError("invalid edit")
    if not set(range(110, 219)) <= {len(x)+len(y) for x, y in product(LS, RS)}:
        raise ValueError("missing lengths")
    # A 19-letter prefix distinguishes orientations, ends and alphabet permutations.
    ends = LS + [s[::-1] for s in RS]
    prefixes = {s[:19].translate(str.maketrans(ABC, "".join(t)))
                for s in ends for t in permutations(ABC)}
    if min(map(len, ends)) < 19 or len(prefixes) != 24*len(ends):
        raise ValueError("ambiguous oriented prefix")
    print("distinct oriented prefixes", len(prefixes))
    ordinary = types(IMAGES)
    check_triples(ordinary | types(LS, True), ordinary, ordinary | types(RS), key)


def local_checks():
    pairs = checks = longest = 0
    # Rotate the first source symbol to a. Relative symbol can be b, c or d.
    for fronts, backs, left, right in [(LS, IMAGES, True, False),
                                       (IMAGES, IMAGES, False, False),
                                       (IMAGES, RS, False, True)]:
        for f, g, a in product(fronts, backs, ABC[1:]):
            pair = f + rotate(g, a)
            no_square(pair)
            pairs += 1
            lo = 0 if left else 54
            hi = len(pair) if right else len(f) + 54
            for gap, letter in product(range(lo, hi+1), ABC):
                longest = max(longest, witness(pair, gap, letter))
                checks += 1
    if longest > 20:
        raise ValueError("insertion witness exceeds claimed bound")
    print("109-block pairs", pairs, "insertions", checks, "max half-length", longest)


if __name__ == "__main__":
    linear_checks()
    local_checks()
