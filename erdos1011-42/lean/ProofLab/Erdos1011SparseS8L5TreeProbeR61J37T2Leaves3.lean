import ProofLab.Erdos1011SparseS8L5TreeProbeR61J37T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 8), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (32, true, 2), (35, true, 4), (40, true, 1), (41, true, 2), (42, true, 2), (50, true, 2), (51, true, 6), (52, true, 2), (53, true, 2), (54, true, 2), (55, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse3)
    (cert := [(0, true, 60), (1, true, 10), (2, true, 27), (3, true, 27), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 2), (10, true, 27), (11, true, 10), (12, true, 60), (13, true, 60), (14, true, 60), (16, true, 27), (17, true, 2), (19, true, 77), (20, true, 27), (21, true, 2), (22, true, 10), (23, true, 20), (25, true, 60), (26, true, 20), (27, true, 2), (30, true, 2), (31, true, 2), (33, true, 8), (34, true, 4), (36, true, 10), (37, true, 23), (38, true, 2), (39, true, 3), (41, true, 77), (42, true, 60), (43, true, 116), (44, true, 33), (45, true, 33), (46, true, 33), (47, true, 33), (48, true, 50), (49, true, 17), (50, true, 27), (51, true, 170), (52, true, 77), (53, true, 27), (54, true, 50), (55, true, 27)])
    (bcert := [(1126, false, 83), (1134, false, 83), (1142, false, 83), (1158, false, 83), (1166, false, 33), (1174, false, 66), (1188, false, 83), (1189, false, 83), (1190, false, 50), (1192, false, 83), (1193, false, 83), (1196, false, 83), (1197, false, 33), (1198, false, 50), (1204, false, 83), (1206, false, 33), (1208, false, 83), (1220, false, 83), (1221, false, 83), (1222, false, 50), (1224, false, 83), (1225, false, 83), (1228, false, 33), (1229, false, 33), (1236, false, 83), (1238, false, 33), (1240, false, 83), (1252, false, 83), (1253, false, 83), (1254, false, 50), (1256, false, 83), (1257, false, 83), (1260, false, 83), (1261, false, 33), (1262, false, 50), (1268, false, 83), (1270, false, 33), (1272, false, 83), (1284, false, 83), (1285, false, 83), (1286, false, 50), (1288, false, 83), (1289, false, 83), (1292, false, 33), (1293, false, 33), (1300, false, 83), (1302, false, 33), (1304, false, 83), (1316, false, 50), (1317, false, 50), (1318, false, 17), (1320, false, 50), (1321, false, 50), (1324, false, 50), (1326, false, 17), (1332, false, 50), (1336, false, 50), (1348, false, 50), (1349, false, 50), (1350, false, 17), (1352, false, 50), (1353, false, 50), (1364, false, 50), (1368, false, 50)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

