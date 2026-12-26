import ProofLab.Erdos1011LPV2S8L7Batch2R127J21T3RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R127 J21 t3: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R127J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 127 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R127J21t3_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R127J21t3_rows []
    [(0, true, 25), (21, true, 25), (24, true, 1), (30, true, 14), (33, true, 11), (36, true, 15), (38, true, 14), (46, true, 25), (52, true, 25), (56, true, 41), (124, true, 15), (132, true, 15), (134, true, 9), (148, true, 1), (158, true, 16), (160, true, 16), (161, true, 24), (163, true, 15), (165, true, 9), (173, true, 9), (178, true, 3), (180, true, 6), (188, true, 6), (189, true, 3), (202, true, 24), (204, true, 1), (212, true, 1), (217, true, 1), (228, true, 1), (309, true, 28), (472, true, 15), (474, true, 15), (487, true, 1), (489, true, 9)]
    [(230, false, 13), (236, false, 13), (260, false, 13), (292, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

