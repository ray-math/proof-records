import ProofLab.Erdos1011LPV2S8L7Batch1R63J21T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R63 J21 t3: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R63J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 63 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 63 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R63J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R63J21t3_rows []
    [(0, true, 9), (30, true, 6), (36, true, 9), (43, true, 3), (46, true, 6), (52, true, 6), (53, true, 1), (56, true, 4), (92, true, 3), (101, true, 5), (124, true, 4), (132, true, 5), (158, true, 6), (161, true, 4), (163, true, 5), (165, true, 3), (173, true, 3), (178, true, 3), (188, true, 3), (204, true, 4), (205, true, 5), (206, true, 6), (212, true, 9), (213, true, 3), (214, true, 3), (216, true, 9), (220, true, 1), (235, true, 3), (236, true, 6), (238, true, 1), (309, true, 5), (472, true, 9), (474, true, 6), (479, true, 3)]
    [(172, false, 5), (230, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

