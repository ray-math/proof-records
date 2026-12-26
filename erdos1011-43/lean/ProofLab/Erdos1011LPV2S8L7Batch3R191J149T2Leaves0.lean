import ProofLab.Erdos1011LPV2S8L7Batch3R191J149T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R191 J149 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R191J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 191 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 191 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R191J149t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R191J149t2_rows []
    [(0, true, 32), (23, true, 11), (30, true, 9), (36, true, 24), (46, true, 20), (52, true, 20), (56, true, 17), (92, true, 12), (101, true, 27), (105, true, 27), (107, true, 32), (134, true, 2), (148, true, 3), (159, true, 3), (161, true, 29), (165, true, 2), (170, true, 12), (173, true, 2), (180, true, 2), (186, true, 12), (188, true, 1), (189, true, 13), (199, true, 9), (200, true, 3), (205, true, 3), (213, true, 3), (220, true, 3), (227, true, 3), (235, true, 15), (239, true, 17), (288, true, 16), (472, true, 27), (473, true, 30), (475, true, 30), (477, true, 15), (481, true, 12), (490, true, 3), (492, true, 2)]
    [(166, false, 5), (172, false, 5)] (by decide +kernel) x
    hrows hbounds hidx

