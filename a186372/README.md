# A186372: permutations whose block leaders have exactly two inversions

Hoechang Ray Kim, 2027-01-02.

Result: for every integer `n >= 0`, the number `T(n, 2)` of permutations of
`[n] = {1, ..., n}` whose block-leading entries (blocks being maximal
increasing consecutive runs) contain exactly two inversions is
`T(n, 2) = C(n+2, 6)`, with the convention `C(N, 6) = 0` for `N < 6`.
In particular the values for `n = 0, 1, 2, ...` begin
`0, 0, 0, 0, 1, 7, 28, 84, 210, 462, 924, 1716, 3003, ...`.

Novelty level: no proof was found in the sources checked on 2027-01-02
(see the two novelty-check rounds recorded in `note.md`). The OEIS entry
itself still records the formula with a request for a proof. This is a
statement about the sources checked, not a claim of absolute priority.

Verification method: a complete analytic proof in `note.md` (leader-set /
rank-pattern encoding, classification of two-inversion rank patterns with
no adjacent consecutive ascending pair, and a Vandermonde summation),
plus `certificate.py`, which independently enumerates all permutations
for `n <= 9`, reconstructs the encoded permutations for `n <= 12`, and
brute-force checks the rank-pattern counts for `m <= 9`. Running
`python3 certificate.py` prints `PASS` with the key counts.
