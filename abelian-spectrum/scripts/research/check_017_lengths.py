"""Check the exact length spectrum in notes/017-lengths.md or print one witness."""

import argparse
from itertools import product
from pathlib import Path

from check_017 import (ABC, K, LEFT, RIGHT, SIZE, check_triples, lift, local,
                       minus, no_square, parikh, rotate, witness)

# Drop i letters from the indicated end of K and attach s in reading order.
LEFT_EDITS = [(36, "aca"), (34, "dc"), (34, "cbc"), (33, "dbabd"),
              (29, "dbcba"), (25, "bc"), (29, "bdbcdbda"), (29, "babdcbdba"),
              (20, "dbdadbd"), (7, "dad"), (11, "acabcdbd"), (12, "cdadbacbab"),
              (6, "bcdca"), (2, "cd")]
RIGHT_EDITS = [(54, "cd"), (56, "dadbadc"), (53, "adacdad"), (42, "cd"),
               (30, "acbc"), (17, "aca"), (10, "adbda"), (3, "dbd"),
               (0, "badabcdbc"), (0, "badacabaca")]
LS = [s + K[i:] for i, s in LEFT_EDITS]
RS = [K[:SIZE-i] + s for i, s in RIGHT_EDITS]
PAIRS = {len(x) + len(y): (x, y) for x, y in product(LS, RS)}
DATA = Path(__file__).with_name("017-witnesses.txt")


def blocks(source, left, right):
    return (rotate(left, source[0])
            + "".join(rotate(K, c) for c in source[1:-1])
            + rotate(right, source[-1]))


def construct(n):
    if n < 12:
        raise ValueError("minimum length is 12")
    if n <= 170:
        return DATA.read_text(encoding="ascii").splitlines()[n-12]
    k = (n + SIZE - 1) // SIZE
    source = "ab"
    while len(source) < k:
        source = blocks(source, LEFT, RIGHT)
    return blocks(source[:k], *PAIRS[n - SIZE*(k-2)])


def shorter():
    # Canonicalize by order of first occurrence. A square in a prefix persists.
    level = [""]
    counts = []
    for n in range(12):
        counts.append(len(level))
        following = []
        for w in level:
            def legal(i, c):
                t = w[:i] + c + w[i:]
                return not any(sorted(t[j:j+h]) == sorted(t[j+h:j+2*h])
                               for h in range(1, len(t)//2+1)
                               for j in range(len(t) - 2*h + 1))
            if not any(legal(i, c) for i in range(n+1) for c in ABC):
                raise ValueError(("shorter example", w))
            if n < 11:
                following.extend(w+c for c in ABC[:len(set(w))+1] if legal(n, c))
        level = following
    print("canonical avoiding counts through length 11", counts)


def small():
    words = DATA.read_text(encoding="ascii").splitlines()
    if list(map(len, words)) != list(range(12, 171)):
        raise ValueError("witness list incomplete")
    checks = longest = 0
    for w in words:
        if not set(w) <= set(ABC):
            raise ValueError("invalid letter")
        no_square(w)
        for gap, c in product(range(len(w)+1), ABC):
            longest = max(longest, witness(w, gap, c))
            checks += 1
    print("small witnesses", len(words), "insertions", checks, "max half-length", longest)


def cuts(forms, left=False):
    result = set()
    for c in ABC:
        col = parikh(rotate(K, c))
        for form in forms:
            word = rotate(form, c)
            for i in range(len(word)+1):
                p = minus(col, parikh(word[i:])) if left else parikh(word[:i])
                result.add((p, col))
    return result


def variable():
    if not set(range(86, 171)) <= PAIRS.keys():
        raise ValueError("length gap")
    for i, s in LEFT_EDITS + RIGHT_EDITS:
        if not (0 <= i <= SIZE and len(s) <= 10 and set(s) <= set(ABC)):
            raise ValueError("invalid edit")
    ordinary = cuts([K])
    check_triples(ordinary | cuts(LS, left=True), ordinary, ordinary | cuts(RS))
    checks = longest = pairs = 0
    for f, g in [(K, K)] + [(x, K) for x in LS] + [(K, y) for y in RS]:
        for x, y in product(ABC, repeat=2):
            if x == y:
                continue
            pair = rotate(f, x) + rotate(g, y)
            no_square(pair)
            pairs += 1
            lo = 42 if f == K else 0
            hi = len(f) + 42 if g == K else len(pair)
            for gap, c in product(range(lo, hi+1), ABC):
                longest = max(longest, witness(pair, gap, c))
                checks += 1
    if longest > 15:
        raise ValueError("insertion witness exceeds claimed bound")
    print("variable pairs", pairs, "insertions", checks, "max half-length", longest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=int, help="generate one word, without running checks")
    args = parser.parse_args()
    if args.word is not None:
        print(construct(args.word))
    else:
        lift()
        local()
        shorter()
        small()
        variable()
