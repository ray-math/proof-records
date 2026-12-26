import ProofLab.Erdos1011LPV2S8L7PilotR55J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R55 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R55J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 55 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 55 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R55J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R55J21t2_rows []
    [(6, true, 4), (15, true, 4), (30, true, 4), (36, true, 4), (43, true, 4), (46, true, 2), (52, true, 4), (56, true, 2), (107, true, 4), (139, true, 4), (140, true, 2), (158, true, 4), (161, true, 2), (184, true, 2), (186, true, 4), (204, true, 4), (219, true, 4), (220, true, 2), (221, true, 4), (236, true, 4), (238, true, 2), (330, true, 3), (474, true, 4)]
    [(174, false, 2), (294, false, 2), (302, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

