import ProofLab.Erdos1011LPV2S8L7Batch1R87J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R87 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R87J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 87 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 87 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R87J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R87J21t2_rows []
    [(0, true, 1), (2, true, 1), (24, true, 1), (36, true, 1), (52, true, 1), (56, true, 1), (160, true, 1), (161, true, 1), (169, true, 1), (171, true, 1), (179, true, 1), (180, true, 1), (188, true, 1), (189, true, 1), (195, true, 1), (197, true, 1), (198, true, 1), (199, true, 1), (212, true, 1), (214, true, 1), (330, true, 1), (474, true, 1)]
    [(142, false, 2), (238, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

