# Completeness of the OEIS A067787 list: π(σ(n)) = φ(n)

Hoechang Ray Kim, 2026-12-29.

## Statement

The positive integers n with π(σ(n)) = φ(n) are exactly

  3, 9, 34, 190, 224, 606, 680, 4128, 6996, 8928.

Scope: OEIS A067787 contains no explicit completeness conjecture, so
this is a completeness proof of the known list, not the resolution
of a stated conjecture. The proof is a paper argument (explicit
prime-number bounds of Dusart, Rosser–Schoenfeld, and Axler reduce
to a finite search) plus a C++ computation certificate. No Lean
formalization. The finite search uses floating-point pruning with
an EPS = 1e-9 margin (estimated accumulated error ~1e-11); it is
not interval-arithmetic certified.

## Files

- `proof.md` — full proof (in Korean): interval condition,
  ω(t) ≤ 18, DFS enumeration of the smooth part, rough-part bound,
  and the final exact check.
- `enumerate2.cpp` — direct sieve check for small n.
- `filter7.cpp`, `filter7.out`, `survivors2.txt`, `remain.txt` —
  candidate filtering stage and its output.
- `exact.cpp`, `exact_results.txt` — exact final check of the
  remaining candidates (all fail; closest case differs by 8).
- `verify.md` — adversarial verification record, including errors
  found in earlier drafts and independent rechecks.
- `novelty.md` — novelty check record (in Korean).

## Novelty and prior work

As of 2026-12-29 we could not find a completeness proof for this
list. "Not found" is not a claim that none exists. Known gaps: the
full OEIS edit history and internal search of arXiv/Zenodo/SSRN/
Palomar were not exhaustively checked (see `novelty.md` and
`verify.md`). The novelty claim is limited to the completeness
proof of the ten-element list.
