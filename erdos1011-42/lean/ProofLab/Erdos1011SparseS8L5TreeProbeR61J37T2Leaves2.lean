import ProofLab.Erdos1011SparseS8L5TreeProbeR61J37T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse2)
    (cert := [(0, true, 9), (1, true, 7), (5, true, 3), (6, true, 1), (7, true, 9), (9, true, 8), (12, true, 1), (13, true, 1), (16, true, 8), (18, true, 8), (21, true, 4), (24, true, 1), (26, true, 8), (27, true, 28), (28, true, 8), (30, true, 8), (31, true, 26), (32, true, 18), (37, true, 4), (38, true, 1), (45, true, 4), (49, true, 8), (50, true, 2), (51, true, 10), (52, true, 2), (53, true, 2), (55, true, 8), (57, true, 16), (61, true, 4), (63, true, 4), (65, true, 4), (69, true, 4), (72, true, 8), (76, true, 1), (81, true, 4), (85, true, 9), (86, true, 10), (87, true, 8), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (93, true, 1), (94, true, 1), (97, true, 1), (100, true, 1), (101, true, 8), (102, false, 26), (103, true, 28), (104, true, 8), (105, true, 26)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1192, false, 1), (1196, false, 1), (1197, false, 1), (1204, false, 1), (1220, false, 1), (1224, false, 1), (1228, false, 1), (1252, false, 1), (1253, false, 1), (1256, false, 1), (1260, false, 1), (1261, false, 1), (1268, false, 1), (1284, false, 1), (1288, false, 1), (1292, false, 1), (1316, false, 1), (1317, false, 1), (1320, false, 1), (1324, false, 1), (1325, false, 1), (1332, false, 1), (1348, false, 1), (1352, false, 1), (1356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse2)
    (cert := [(0, true, 1), (3, true, 1), (7, true, 1), (9, true, 1), (11, true, 1), (15, true, 1), (17, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (26, true, 1), (29, true, 1), (30, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (39, true, 21), (46, true, 2), (49, true, 2), (53, true, 4), (56, true, 2), (59, true, 4), (62, true, 2), (63, true, 1), (64, true, 1), (67, true, 1), (68, true, 1), (74, true, 4), (80, true, 1), (85, true, 1), (86, true, 1), (101, true, 1), (103, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse2)
    (cert := [(0, true, 7), (2, true, 10), (4, true, 4), (5, true, 7), (7, true, 7), (8, true, 2), (9, true, 4), (17, true, 1), (20, true, 1), (21, true, 4), (26, true, 34), (30, true, 1), (33, true, 7), (34, true, 10), (35, true, 7), (36, true, 4), (40, true, 40), (41, true, 30), (44, true, 4), (48, true, 1), (52, true, 5), (55, true, 1), (58, true, 5), (60, true, 4), (63, true, 4), (65, true, 2), (67, true, 2), (69, true, 8), (75, true, 3), (78, true, 2), (79, true, 1), (83, true, 1), (84, true, 1), (85, true, 10), (86, true, 7), (87, true, 4), (88, true, 9), (92, true, 3), (93, true, 3), (94, true, 3), (95, true, 3), (96, true, 3), (98, true, 3), (99, true, 3), (101, true, 34), (102, true, 23), (103, true, 40), (104, false, 30)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1166, false, 3), (1174, false, 3), (1188, false, 6), (1189, false, 6), (1190, false, 3), (1192, false, 6), (1193, false, 3), (1196, false, 6), (1197, false, 3), (1198, false, 3), (1204, false, 6), (1206, false, 3), (1208, false, 6), (1220, false, 6), (1221, false, 6), (1222, false, 3), (1224, false, 3), (1225, false, 3), (1228, false, 3), (1229, false, 3), (1236, false, 3), (1240, false, 3), (1252, false, 6), (1253, false, 6), (1254, false, 3), (1256, false, 6), (1257, false, 3), (1260, false, 6), (1261, false, 3), (1262, false, 3), (1268, false, 6), (1270, false, 3), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 3), (1288, false, 3), (1289, false, 3), (1292, false, 3), (1293, false, 3), (1300, false, 3), (1304, false, 3), (1316, false, 3), (1317, false, 3), (1320, false, 3), (1324, false, 3), (1332, false, 3), (1336, false, 3), (1348, false, 3), (1349, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse2)
    (cert := [(0, true, 28), (1, true, 16), (5, true, 18), (7, true, 28), (9, true, 22), (10, true, 6), (12, true, 6), (14, true, 6), (16, true, 22), (20, true, 22), (23, true, 10), (25, true, 6), (29, true, 8), (30, true, 14), (33, true, 22), (34, true, 26), (35, true, 84), (36, true, 10), (38, true, 6), (40, true, 96), (42, true, 22), (43, true, 22), (45, true, 10), (47, true, 22), (50, true, 12), (51, true, 12), (52, true, 20), (54, true, 62), (58, true, 44), (61, true, 10), (63, true, 10), (66, true, 10), (70, true, 12), (71, true, 2), (72, true, 6), (73, true, 12), (77, true, 6), (81, true, 10), (82, true, 1), (85, true, 28), (86, true, 34), (87, true, 22), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (93, true, 6), (94, true, 6), (97, true, 6), (100, true, 6), (102, true, 110), (103, true, 96), (104, true, 44), (105, false, 84)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1192, false, 6), (1196, false, 6), (1197, false, 6), (1204, false, 6), (1220, false, 6), (1224, false, 6), (1228, false, 6), (1252, false, 6), (1253, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 6), (1268, false, 6), (1284, false, 6), (1288, false, 6), (1292, false, 6), (1316, false, 6), (1317, false, 6), (1320, false, 6), (1324, false, 6), (1325, false, 6), (1332, false, 6), (1348, false, 6), (1352, false, 6), (1356, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

