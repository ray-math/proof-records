# Adversarial verification record

- Candidate count cross-check: 3,303,669 candidates in the index ≤ 41
  range, matching the paper's number exactly → same generation framework.
- Reproduction of the paper's test: 48 types, matching the paper → the
  paper's code implements the §5 formula as written; the same check gives
  a counterexample showing that formula misses x = p/a5
  (q=2, c=(0,1,1), p=10, a=(2,1,5,1), a5=2: passes the paper's test, but
  in fact v2/2 ∈ Λ+L, so the minimal L1 distance is 1/2).
- Correct test: minimal L1 distance over all subgroup elements > 1.
  36 types at index ≤ 41; all representatives rechecked with an
  independent Python implementation (exact Fraction arithmetic), all with
  minimal distance > 1. Λ_A (index 4, minimum 3/2) and Λ_B (index 8,
  minimum 5/4) confirmed present.
- Index 42..98: 265,966,689 candidates, zero survivors. Runtime 36
  seconds, exact integer arithmetic only.
- Bound: B(5) ≈ 98.70 recomputed. The loop p < 99 covers every candidate
  of index ≤ 98 (since a5 ≤ q, p ≤ index).
- Remaining prerequisites: completeness of the 4-dimensional
  classification, the Case 1 list of 83 types, p*_5 = 41 (all cited).
