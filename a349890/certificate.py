#!/usr/bin/env python3
"""Finite cross-checks for the A349890 triangle.

The analytic proof in note.md covers all cases.  This standard-library
script independently checks the initial rows, direct generation, the key
lemmas, the inverse construction, and the recurrence over finite ranges.
"""


def e_of(n):
    """Return 1 + floor(log_2(n)) for n >= 1."""
    return n.bit_length()


def c_of(e):
    return (4**e - 1) // 3


def tri(b):
    return b * (b + 1) // 2


def triangle(n, k):
    e = e_of(n)
    return n * (1 << e) - c_of(e) - k * (k - 1) // 2


def first_in_row(n):
    return triangle(n, 1)


def last_in_row(n):
    return triangle(n, n)


def check_initial_rows():
    expected = [
        [1],
        [3, 2],
        [7, 6, 4],
        [11, 10, 8, 5],
        [19, 18, 16, 13, 9],
        [27, 26, 24, 21, 17, 12],
        [35, 34, 32, 29, 25, 20, 14],
        [43, 42, 40, 37, 33, 28, 22, 15],
        [59, 58, 56, 53, 49, 44, 38, 31, 23],
        [75, 74, 72, 69, 65, 60, 54, 47, 39, 30],
        [91, 90, 88, 85, 81, 76, 70, 63, 55, 46, 36],
        [107, 106, 104, 101, 97, 92, 86, 79, 71, 62, 52, 41],
    ]
    for n, row in enumerate(expected, start=1):
        actual = [triangle(n, k) for k in range(1, n + 1)]
        assert actual == row, (n, actual, row)
    return len(expected)


def check_direct_generation(limit_n=2000, coverage=20000):
    seen = {}
    for n in range(1, limit_n + 1):
        for k in range(1, n + 1):
            value = triangle(n, k)
            assert value >= 1, (n, k, value)
            assert value not in seen, (value, seen.get(value), (n, k))
            seen[value] = (n, k)
    missing = [v for v in range(1, coverage + 1) if v not in seen]
    assert not missing, missing[:20]
    return len(seen), coverage


def check_monotonicity_and_blocks(limit_t=50000, limit_e=40):
    for t in range(1, limit_t + 1):
        assert first_in_row(t + 1) - first_in_row(t) == 1 << e_of(t), t
        assert last_in_row(t + 1) - last_in_row(t) == (1 << e_of(t)) - t, t
        assert last_in_row(t + 1) > last_in_row(t), t

    for e in range(1, limit_e + 1):
        upper = first_in_row((1 << e) - 1)
        lower_two_blocks_later = last_in_row(1 << (e + 1))
        assert upper == (2 * 4**e - 3 * (1 << e) + 1) // 3, e
        assert lower_two_blocks_later == (2 * 4**e + 3 * (1 << e) + 1) // 3, e
        assert lower_two_blocks_later - upper == 1 << (e + 1), e
    return limit_t, limit_e


def check_triangular_residues(limit_e=14, dichotomy_limit_e=10):
    for e in range(1, limit_e + 1):
        residues = [tri(b) % (1 << e) for b in range(1 << e)]
        assert sorted(residues) == list(range(1 << e)), e

    for e in range(1, dichotomy_limit_e + 1):
        inverse = {tri(b) % (1 << e): b for b in range(1 << e)}
        for b_prime in range(1 << (e + 1)):
            b = inverse[tri(b_prime) % (1 << e)]
            assert b_prime == b or b_prime == (1 << (e + 1)) - b - 1, (
                e,
                b,
                b_prime,
            )
    return limit_e, dichotomy_limit_e


def inverse_by_recursion(v, keep_history=False):
    """Construct the representation using the stay/reflect recursion.

    At scale e, b is the unique residue class representative in
    [0, 2^e) with tri(b) = -v - C_e (mod 2^e).  The first scale with
    n_e < 2^e is selected, exactly as in the proof.
    """
    target = (-v - c_of(1)) % 2
    b = 0 if tri(0) % 2 == target else 1
    e = 1
    history = []
    while True:
        numerator = v + tri(b) + c_of(e)
        assert numerator % (1 << e) == 0, (v, e, b, numerator)
        n = numerator // (1 << e)
        history.append((e, n, b))
        if n < (1 << e):
            return (e, n, b, history) if keep_history else (e, n, b)

        e += 1
        candidates = (b, (1 << e) - b - 1)
        target = (-v - c_of(e)) % (1 << e)
        matches = [x for x in candidates if tri(x) % (1 << e) == target]
        assert len(matches) == 1, (v, e, candidates, target, matches)
        b = matches[0]


def inverse_by_brute_force(v):
    """Construct the same representation by scanning every b at each scale."""
    e = 1
    while True:
        target = (-v - c_of(e)) % (1 << e)
        matches = [b for b in range(1 << e) if tri(b) % (1 << e) == target]
        assert len(matches) == 1, (v, e, matches)
        b = matches[0]
        numerator = v + tri(b) + c_of(e)
        assert numerator % (1 << e) == 0, (v, e, b, numerator)
        n = numerator // (1 << e)
        if n < (1 << e):
            return e, n, b
        e += 1


def check_inverse(limit_v=100000, brute_limit_v=2000, transition_limit_v=20000):
    for v in range(1, limit_v + 1):
        e, n, b = inverse_by_recursion(v)
        assert (1 << (e - 1)) <= n < (1 << e), (v, e, n, b)
        assert 0 <= b < n, (v, e, n, b)
        assert triangle(n, b + 1) == v, (v, e, n, b, triangle(n, b + 1))

    for v in range(1, brute_limit_v + 1):
        assert inverse_by_brute_force(v) == inverse_by_recursion(v), v
    for v in (9999, 10000, 65535, 65536, 100000):
        assert inverse_by_brute_force(v) == inverse_by_recursion(v), v

    stay = 0
    reflect = 0
    for v in range(1, transition_limit_v + 1):
        _, _, _, history = inverse_by_recursion(v, keep_history=True)
        if len(history) == 1:
            continue
        e, n, b = history[-1]
        _, n_prev, b_prev = history[-2]
        assert n_prev >= 1 << (e - 1), (v, history)
        if b == b_prev:
            stay += 1
            assert 2 * n == n_prev + (1 << (e - 1)), (v, history)
        else:
            reflect += 1
            assert b == (1 << e) - b_prev - 1, (v, history)
            assert 2 * n == n_prev + (1 << e) - 2 * b_prev - 1 + (1 << (e - 1)), (
                v,
                history,
            )
    return limit_v, brute_limit_v, transition_limit_v, stay, reflect


def check_recurrence(limit_n=1000):
    checks = 0
    for n in range(4, limit_n + 1):
        shift = 1 << (e_of(n - 1) - e_of(n - 2))
        m = n - 1 - shift
        for k in range(2, n - 1):
            lhs = triangle(n, k)
            rhs = triangle(n - 1, k) + triangle(n - 1, k - 1) - triangle(m, k - 1)
            assert lhs == rhs, (n, k, m, lhs, rhs)
            checks += 1
    return limit_n, checks


def main():
    rows = check_initial_rows()
    entries, coverage = check_direct_generation()
    monotonicity_t, block_e = check_monotonicity_and_blocks()
    residue_e, dichotomy_e = check_triangular_residues()
    inverse_v, brute_v, transition_v, stay, reflect = check_inverse()
    recurrence_n, recurrence_checks = check_recurrence()

    print(f"initial rows checked: {rows}")
    print(f"direct entries checked with no duplicates: {entries}")
    print(f"direct coverage checked: 1..{coverage}")
    print(f"monotonicity increments checked: t=1..{monotonicity_t}")
    print(f"block separation checked: e=1..{block_e}")
    print(f"triangular residue bijection checked: e=1..{residue_e}")
    print(f"stay/reflect dichotomy checked: e=1..{dichotomy_e}")
    print(f"inverse construction checked: v=1..{inverse_v}")
    print(f"brute-force inverse agreement checked: v=1..{brute_v} plus selected values")
    print(
        "transition formulas checked: "
        f"v=1..{transition_v} (stay={stay}, reflect={reflect})"
    )
    print(f"recurrence checked: n=4..{recurrence_n} ({recurrence_checks} cases)")
    print("PASS")


if __name__ == "__main__":
    main()
