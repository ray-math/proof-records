import ProofLab.Erdos1011LPV2S8L5Probe1R31J5T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l5 R31 J5 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R31J5t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 31 5 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 31 5 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R31J5t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R31J5t2_rows []
    [(0, true, 3), (11, true, 3), (21, true, 3), (22, true, 3), (56, true, 9), (151, true, 1), (241, true, 1), (298, true, 1), (342, true, 1), (348, true, 3), (349, true, 3), (350, true, 3), (351, true, 3), (355, true, 1), (363, true, 3), (364, true, 1), (365, true, 3), (366, true, 2), (367, true, 3), (368, true, 1), (373, true, 3), (374, true, 3), (375, true, 3), (378, true, 3), (402, true, 3), (403, true, 3), (404, true, 3), (406, true, 3), (563, true, 1), (564, true, 5)]
    [] (by decide +kernel) x
    hrows hbounds hidx

