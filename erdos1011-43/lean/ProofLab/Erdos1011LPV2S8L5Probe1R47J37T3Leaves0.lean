import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l5 R47 J37 t3: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t3_rows [⟨[(229, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 2), (5, true, 2), (14, true, 2), (21, true, 2), (23, true, 2), (36, true, 2), (46, true, 2), (129, true, 2), (151, true, 1), (187, true, 1), (192, true, 7), (217, true, 2), (239, true, 1), (278, true, 1), (286, true, 2), (295, true, 1), (301, true, 2), (323, true, 2), (328, true, 2), (332, true, 1), (343, true, 1), (357, true, 1), (365, true, 3), (405, true, 1), (422, true, 1), (427, true, 1), (428, true, 1), (521, true, 1), (662, true, 2), (664, true, 2), (1011, false, 7)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t3_rows [⟨[(229, (1 : Int))], none, some (0 : Int)⟩]
    [(6, true, 55), (21, true, 55), (23, true, 55), (36, true, 55), (38, true, 44), (46, true, 55), (56, true, 11), (127, true, 11), (129, true, 55), (151, true, 9), (187, true, 9), (193, true, 55), (216, true, 11), (217, true, 55), (241, true, 9), (278, true, 9), (286, true, 55), (287, true, 11), (295, true, 9), (301, true, 11), (302, true, 55), (323, true, 44), (325, true, 33), (328, true, 55), (331, true, 1), (332, true, 8), (344, true, 9), (359, true, 9), (364, true, 37), (368, true, 38), (405, true, 9), (422, true, 1), (427, true, 37), (428, true, 37), (521, true, 9), (522, true, 24), (662, true, 55), (664, true, 55), (1011, true, 55)]
    [] (by decide +kernel) x
    hrows hbounds hidx

