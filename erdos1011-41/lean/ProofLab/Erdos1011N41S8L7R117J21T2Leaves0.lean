import ProofLab.Erdos1011N41S8L7R117J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R117J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 117 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 117 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R117J21t2_sparse0)
    (cert := [(0, true, 26), (1, true, 2), (2, true, 24), (3, true, 2), (4, true, 26), (5, true, 2), (6, true, 26), (7, true, 2), (8, true, 4), (9, true, 6), (10, true, 4), (11, true, 2), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 1), (21, true, 10), (22, true, 2), (23, true, 6), (24, true, 6), (25, true, 12), (26, true, 3), (27, true, 26), (28, true, 2), (29, true, 45), (30, true, 1), (31, true, 1), (32, true, 21), (33, true, 24), (34, true, 22), (35, true, 2)])
    (bcert := [(1126, false, 24), (1132, false, 21), (1133, false, 21), (1142, false, 24), (1158, false, 24), (1164, false, 21), (1165, false, 21), (1190, false, 24), (1196, false, 21), (1206, false, 2), (1252, false, 45), (1253, false, 45), (1254, false, 24), (1256, false, 45), (1257, false, 45), (1260, false, 21), (1268, false, 45), (1269, false, 45), (1272, false, 45), (1273, false, 45), (1284, false, 45), (1285, false, 23), (1286, false, 24), (1288, false, 23), (1289, false, 23), (1292, false, 21), (1316, false, 45), (1318, false, 24), (1320, false, 43), (1324, false, 21), (1332, false, 43), (1336, false, 43)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R117J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
