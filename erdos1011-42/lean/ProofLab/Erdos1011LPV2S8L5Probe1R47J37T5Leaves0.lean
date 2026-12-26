import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T5RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l5 R47 J37 t5: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t5_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t5_rows []
    [(3, true, 2), (6, true, 2), (21, true, 2), (36, true, 2), (46, true, 2), (56, true, 4), (127, true, 2), (128, true, 2), (129, true, 2), (217, true, 2), (287, true, 2), (288, true, 2), (301, true, 2), (302, true, 2), (364, true, 2), (365, true, 2), (370, true, 2), (422, true, 2), (423, true, 2), (427, true, 2), (522, true, 3), (663, true, 2), (664, true, 2)]
    [(246, false, 4), (294, false, 2), (300, false, 2), (310, false, 12)] (by decide +kernel) x
    hrows hbounds hidx

