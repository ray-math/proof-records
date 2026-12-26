import ProofLab.Erdos1011LPV2S8L7Batch2R119J21T4RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R119 J21 t4: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R119J21t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 119 21 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R119J21t4_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R119J21t4_rows []
    [(0, true, 6), (3, true, 2), (24, true, 4), (30, true, 4), (36, true, 4), (52, true, 6), (56, true, 10), (134, true, 2), (138, true, 6), (139, true, 4), (140, true, 4), (158, true, 4), (160, true, 4), (161, true, 6), (165, true, 2), (173, true, 2), (180, true, 2), (184, true, 6), (186, true, 4), (188, true, 2), (212, true, 4), (214, true, 6), (330, true, 7), (472, true, 4), (474, true, 4), (489, true, 2)]
    [(268, false, 4), (300, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

