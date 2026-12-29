# Closing the completeness gap in the classification of 5-dimensional free admissible lattices

Hoechang Ray Kim, 2026-12-29.

## Result

In the 85-type classification of Wang–Xiang–Zhang (arXiv:2612.28385v1,
2026-12-17), the bound [Λ:L] ≤ 41 is used without justification. We show
the conclusion holds even after removing that bound: there is no
5-dimensional free admissible lattice of index ≥ 42. Therefore (assuming
the correctness of the 83 types in Case 1) the list of 85 types is complete.

## Argument

1. **Bound**: by the paper's Lemma 2.4 (Blichfeldt) formula,
   B(5) = ⌊168/(24π)⌋^{5/2} · (42/8) · Γ(7/2)
   = 2^{5/2} · 5.25 · 3.323… ≈ 98.70. By Corollary 2.8, [Λ:L] < B(5),
   so the index is at most 98.
2. **Case 1** (d=1): the index equals p ≤ p*_5 = 41 (Bantegnie). A lattice
   of index ≥ 42 is automatically not in Case 1.
3. **Enumeration outside Case 1**: for the five 4-dimensional sections
   (q;c) ∈ {(2;0,1,1), (2;1,1,1), (3;1,1,1), (4;2,1,1), (5;2,2,1)},
   generate all candidates with p < 99, a5 | gcd(p,q),
   a_i ≡ c_i a4 (mod a5), 0 ≤ a_i < p, gcd(p,a1,…,a5) = 1, and index
   pq/a5 ∈ [42,98]. There are 265,966,689 candidates.
4. **Test**: for a candidate lattice Λ = [Λ', v], check that for every
   combination r·g1 + x·g2 (0 ≤ r < q, 0 ≤ x < p, (r,x) ≠ (0,0)) of the
   generators g1 = (c1,c2,c3,1,0)/q and g2 = (a1,…,a4,a5)/p of Λ/L, the
   sum of coordinatewise distances to integers Σ‖·‖_Z exceeds 1, using
   exact integer arithmetic (common denominator pq). This is equivalent
   to O ∩ Λ = {0, ±v_i}.
5. **Outcome**: zero survivors. There is no free admissible lattice of
   index in 42..98.

## Side finding: a defect in the paper's test

The test in the paper's §5 only checks x ≤ ⌊(p−1)/a5⌋ and takes the last
term to be a5x/p. It misses the case x = p/a5 (where the last coordinate
is an integer), so that formula alone does not decide admissibility.
Reproducing the paper's formula gives 3,303,669 candidates, 6,430
survivors, and 48 types, matching the paper's numbers exactly. With the
correct test (full subgroup check) there are 1,971 survivors and 36
types. The difference of 12 types comes from candidates with a5 > 1,
where Λ does not contain L, so what was classified appears to be
(Λ+L)/L rather than Λ/L. The final conclusion (85 types) is likely
unaffected, but the argument as written needs repair at this point as
well.

## Levels

- Human argument: recomputation of the bound and identification of the
  gap structure (reusing the paper's framework).
- Computational certificate: C++ enumeration (`enum.cpp`), exact integer
  arithmetic. The candidate count in the index ≤ 41 range matches the
  paper exactly (3,303,669), and the minimal L1 distances of the 36 type
  representatives were rechecked with an independent Python implementation.
- Lean formalization: none (optional).

## Prerequisites and limitations

- Completeness of the 4-dimensional classification, correctness of the
  Case 1 list of 83 types, and Bantegnie's p*_5 = 41 are cited
  prerequisites. This work newly shows only the absence of lattices of
  index ≥ 42.
- Novelty is at the level of "no record found of the gap being closed"
  (see novelty.md).
