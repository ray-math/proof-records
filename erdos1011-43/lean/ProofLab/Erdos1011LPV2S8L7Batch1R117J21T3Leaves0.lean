import ProofLab.Erdos1011LPV2S8L7Batch1R117J21T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R117 J21 t3: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R117J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 117 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 117 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R117J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R117J21t3_rows []
    [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (36, true, 2), (43, true, 2), (46, true, 2), (52, true, 2), (56, true, 4), (158, true, 2), (160, true, 2), (161, true, 2), (197, true, 2), (199, true, 2), (200, true, 2), (217, true, 2), (219, true, 2), (221, true, 2), (372, true, 3), (474, true, 2)]
    [] (by decide +kernel) x
    hrows hbounds hidx

