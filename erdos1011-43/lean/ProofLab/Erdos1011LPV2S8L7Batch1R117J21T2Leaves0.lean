import ProofLab.Erdos1011LPV2S8L7Batch1R117J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R117 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R117J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 117 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 117 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R117J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R117J21t2_rows []
    [(0, true, 26), (3, true, 2), (21, true, 24), (30, true, 2), (36, true, 26), (43, true, 2), (46, true, 26), (52, true, 2), (56, true, 4), (97, true, 6), (108, true, 4), (109, true, 2), (134, true, 1), (158, true, 2), (160, true, 2), (161, true, 2), (169, true, 6), (185, true, 4), (186, true, 2), (188, true, 1), (196, true, 8), (197, true, 2), (200, true, 2), (206, true, 6), (214, true, 6), (221, true, 12), (330, true, 3), (472, true, 26), (474, true, 2), (538, true, 45), (558, true, 1), (571, true, 1), (581, true, 21), (582, true, 24), (586, true, 22), (604, true, 2)]
    [(1126, false, 24), (1132, false, 21), (1133, false, 21), (1142, false, 24), (1158, false, 24), (1164, false, 21), (1165, false, 21), (1190, false, 24), (1196, false, 21), (1206, false, 2), (1252, false, 45), (1253, false, 45), (1254, false, 24), (1256, false, 45), (1257, false, 45), (1260, false, 21), (1268, false, 45), (1269, false, 45), (1272, false, 45), (1273, false, 45), (1284, false, 45), (1285, false, 23), (1286, false, 24), (1288, false, 23), (1289, false, 23), (1292, false, 21), (1316, false, 45), (1318, false, 24), (1320, false, 43), (1324, false, 21), (1332, false, 43), (1336, false, 43)] (by decide +kernel) x
    hrows hbounds hidx

