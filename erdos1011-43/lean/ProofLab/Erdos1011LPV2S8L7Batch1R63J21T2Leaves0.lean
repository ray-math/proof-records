import ProofLab.Erdos1011LPV2S8L7Batch1R63J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R63 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R63J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 63 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 63 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R63J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R63J21t2_rows []
    [(0, true, 4), (3, true, 1), (11, true, 1), (21, true, 2), (30, true, 1), (36, true, 3), (43, true, 1), (46, true, 4), (52, true, 2), (56, true, 1), (101, true, 1), (105, true, 1), (124, true, 1), (132, true, 1), (158, true, 1), (161, true, 1), (163, true, 1), (204, true, 2), (205, true, 1), (214, true, 3), (218, true, 1), (221, true, 1), (236, true, 1), (238, true, 1), (309, true, 1), (472, true, 2), (474, true, 1), (538, true, 3), (576, true, 3), (592, true, 1), (597, true, 2)]
    [(1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1269, false, 3), (1270, false, 3), (1272, false, 3), (1273, false, 3), (1284, false, 3), (1286, false, 3), (1292, false, 3), (1294, false, 3)] (by decide +kernel) x
    hrows hbounds hidx

