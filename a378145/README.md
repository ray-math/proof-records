# OEIS A378145: two conjectured triangle identities

Hoechang Ray Kim, 2027-01-02.

Result: Both conjectures recorded in OEIS A378145 are proved. For the
triangle `T(n,k)`, `0 <= k <= n`, defined in `note.md`:

1. `sum_{i=0}^{n-k} binomial(i+m-1, i) * T(n, i+k) = T(n+m, m+k)`
   for every `m >= 1`;
2. `sum_{k=0}^{n} (1 + floor(k/2)) * T(n, k) = A000108(n+1)`
   for every `n >= 0`, where `A000108(r) = binomial(2r, r)/(r+1)`.

Novelty level: no proof found in sources checked on 2027-01-02 (see the
novelty checklist in `note.md`). The proof is short once the column
generating functions are identified, so the result is a modest
housekeeping theorem rather than a deep advance; see the honest
assessment in `note.md`.

Verification: complete paper proof in `note.md`, plus the exact-integer
certificate `certificate.py` (run `python3 certificate.py`; it prints
`PASS` with case counts).
