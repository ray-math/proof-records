import ProofLab.Erdos1011N41S8L5R47J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse7)
    (cert := [(0, true, 44), (1, true, 22), (2, true, 20), (3, true, 22), (4, true, 2), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 2), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 2), (13, true, 22), (14, true, 44), (15, true, 22), (16, true, 2), (17, true, 2), (18, true, 22), (19, true, 2), (20, true, 22), (21, true, 22), (22, true, 22), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 16), (27, true, 8), (28, true, 2), (29, true, 22), (30, true, 16), (31, true, 8), (32, true, 2), (33, true, 9), (34, true, 44), (35, true, 44), (36, true, 22), (37, true, 66), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 22), (42, true, 22), (43, true, 66), (44, true, 22), (45, true, 44)])
    (bcert := [(1140, false, 44), (1142, false, 44), (1144, false, 44), (1172, false, 44), (1174, false, 22), (1176, false, 44), (1188, false, 44), (1189, false, 44), (1190, false, 44), (1192, false, 44), (1193, false, 44), (1196, false, 44), (1197, false, 22), (1198, false, 44), (1204, false, 22), (1206, false, 22), (1208, false, 22), (1220, false, 44), (1221, false, 44), (1222, false, 22), (1224, false, 44), (1225, false, 44), (1228, false, 22), (1229, false, 22), (1230, false, 22), (1236, false, 22), (1240, false, 22), (1252, false, 44), (1253, false, 44), (1254, false, 44), (1256, false, 44), (1257, false, 44), (1260, false, 44), (1261, false, 22), (1262, false, 44), (1268, false, 22), (1270, false, 22), (1272, false, 22), (1284, false, 44), (1285, false, 44), (1286, false, 22), (1288, false, 44), (1289, false, 44), (1292, false, 22), (1293, false, 22), (1294, false, 22), (1300, false, 22), (1304, false, 22), (1316, false, 22), (1317, false, 22), (1318, false, 22), (1320, false, 22), (1321, false, 22), (1324, false, 22), (1326, false, 22), (1348, false, 22), (1349, false, 22), (1352, false, 22), (1353, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
