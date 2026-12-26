import ProofLab.Erdos1011LPV2S8L7Batch3R215J149T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R215 J149 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R215J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 215 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 215 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R215J149t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R215J149t2_rows []
    [(0, true, 3), (36, true, 5), (43, true, 5), (52, true, 8), (56, true, 5), (82, true, 4), (96, true, 8), (97, true, 4), (98, true, 8), (105, true, 5), (108, true, 5), (148, true, 2), (149, true, 1), (156, true, 5), (161, true, 5), (178, true, 5), (182, true, 5), (188, true, 5), (192, true, 5), (205, true, 3), (214, true, 3), (218, true, 1), (221, true, 2), (227, true, 3), (288, true, 5), (472, true, 5), (473, true, 8), (475, true, 8), (477, true, 5), (490, true, 3)]
    [(110, false, 10), (134, false, 6), (172, false, 5), (174, false, 5)] (by decide +kernel) x
    hrows hbounds hidx

