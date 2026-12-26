import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T4RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l5 R47 J37 t4: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t4_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t4_rows []
    [(3, true, 2), (6, true, 2), (21, true, 2), (36, true, 2), (46, true, 2), (56, true, 4), (128, true, 2), (129, true, 2), (288, true, 2), (301, true, 2), (302, true, 2), (323, true, 2), (325, true, 2), (327, true, 2), (364, true, 2), (365, true, 2), (370, true, 2), (422, true, 2), (423, true, 2), (427, true, 2), (522, true, 3), (663, true, 2), (664, true, 2)]
    [(182, false, 2), (246, false, 6), (294, false, 4), (300, false, 2), (310, false, 6)] (by decide +kernel) x
    hrows hbounds hidx

