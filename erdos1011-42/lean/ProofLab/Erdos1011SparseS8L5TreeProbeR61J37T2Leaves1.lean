import ProofLab.Erdos1011SparseS8L5TreeProbeR61J37T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse1)
    (cert := [(0, true, 8), (1, true, 3), (2, true, 7), (3, true, 9), (4, true, 5), (5, true, 6), (8, true, 9), (10, true, 8), (14, true, 2), (15, true, 2), (18, true, 4), (19, true, 1), (20, true, 7), (23, true, 46), (28, true, 8), (30, true, 4), (33, true, 4), (34, true, 8), (35, true, 8), (42, true, 8), (45, true, 4), (50, true, 3), (51, true, 9), (52, true, 4), (55, true, 4), (57, true, 8), (60, true, 8), (63, true, 8), (65, true, 1), (67, true, 7), (70, true, 16), (79, true, 1), (85, true, 4), (86, true, 9), (87, true, 8), (88, true, 8), (89, true, 3), (99, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (107, true, 1), (109, false, 46), (110, true, 8), (111, true, 8)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1166, false, 2), (1174, false, 1), (1188, false, 2), (1189, false, 2), (1190, false, 1), (1192, false, 2), (1193, false, 1), (1196, false, 2), (1197, false, 2), (1198, false, 1), (1204, false, 2), (1206, false, 1), (1208, false, 2), (1220, false, 2), (1221, false, 2), (1222, false, 1), (1224, false, 1), (1225, false, 1), (1228, false, 2), (1229, false, 2), (1230, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 2), (1253, false, 2), (1254, false, 1), (1256, false, 2), (1257, false, 1), (1260, false, 2), (1261, false, 2), (1262, false, 1), (1268, false, 2), (1270, false, 1), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 1), (1288, false, 1), (1289, false, 1), (1292, false, 2), (1293, false, 2), (1294, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1317, false, 1), (1320, false, 1), (1324, false, 1), (1325, false, 1), (1332, false, 1), (1336, false, 1), (1348, false, 1), (1349, false, 1), (1356, false, 1), (1357, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (6, true, 8), (7, true, 6), (8, true, 8), (10, true, 8), (12, true, 6), (14, true, 6), (15, true, 8), (16, true, 8), (17, true, 2), (18, true, 4), (21, true, 2), (24, true, 8), (25, true, 76), (29, true, 14), (37, true, 2), (41, true, 2), (46, true, 8), (47, true, 6), (49, true, 28), (52, true, 4), (53, true, 8), (54, true, 2), (56, true, 28), (61, true, 2), (63, true, 2), (67, true, 2), (69, true, 6), (71, true, 8), (73, true, 2), (83, true, 2), (84, true, 5), (86, true, 8), (87, true, 8), (88, true, 8), (109, true, 8), (110, false, 14), (111, false, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse1)
    (cert := [(0, true, 58), (1, true, 14), (5, true, 66), (8, true, 58), (9, true, 20), (10, true, 36), (12, true, 24), (13, true, 22), (15, true, 60), (16, true, 60), (20, true, 36), (21, true, 24), (24, true, 36), (26, true, 146), (27, true, 306), (30, true, 60), (32, true, 66), (36, true, 60), (44, true, 60), (47, true, 60), (48, true, 80), (50, true, 20), (51, true, 20), (52, true, 36), (53, true, 24), (55, true, 42), (57, true, 78), (59, true, 36), (61, true, 12), (62, true, 12), (63, true, 36), (64, true, 24), (66, true, 60), (72, true, 131), (77, true, 22), (80, true, 11), (82, true, 30), (86, true, 58), (87, true, 58), (88, true, 36), (89, true, 66), (96, true, 11), (99, true, 22), (100, true, 11), (101, true, 22), (102, true, 22), (103, true, 22), (104, true, 11), (106, true, 11), (107, true, 11), (108, true, 11), (109, true, 36), (110, false, 126), (111, true, 146), (112, false, 306)])
    (bcert := [(1126, false, 44), (1134, false, 44), (1142, false, 44), (1158, false, 44), (1166, false, 44), (1174, false, 22), (1188, false, 44), (1189, false, 44), (1190, false, 22), (1192, false, 44), (1193, false, 22), (1196, false, 44), (1197, false, 44), (1198, false, 22), (1204, false, 44), (1206, false, 22), (1208, false, 22), (1220, false, 44), (1221, false, 22), (1222, false, 22), (1224, false, 22), (1225, false, 11), (1228, false, 44), (1229, false, 22), (1230, false, 22), (1236, false, 22), (1240, false, 11), (1252, false, 44), (1253, false, 44), (1254, false, 22), (1256, false, 44), (1257, false, 22), (1260, false, 44), (1261, false, 44), (1262, false, 22), (1268, false, 44), (1270, false, 22), (1272, false, 22), (1284, false, 44), (1285, false, 22), (1286, false, 22), (1288, false, 22), (1289, false, 11), (1292, false, 44), (1293, false, 22), (1294, false, 22), (1300, false, 22), (1304, false, 11), (1316, false, 22), (1317, false, 22), (1320, false, 22), (1324, false, 22), (1325, false, 22), (1332, false, 22), (1348, false, 22), (1356, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse1)
    (cert := [(0, true, 427), (1, true, 195), (5, true, 339), (8, true, 302), (10, true, 195), (11, true, 138), (12, true, 201), (14, true, 396), (16, true, 195), (18, true, 201), (19, true, 64), (22, true, 119), (24, true, 195), (26, true, 534), (28, true, 195), (30, true, 396), (31, true, 2475), (37, true, 64), (38, true, 107), (39, true, 220), (40, true, 107), (43, true, 64), (47, true, 396), (48, true, 132), (50, true, 528), (51, true, 132), (53, true, 396), (57, true, 792), (58, true, 119), (62, true, 64), (63, true, 70), (68, true, 64), (69, true, 131), (71, true, 131), (73, true, 195), (74, true, 3), (75, true, 6), (76, true, 226), (78, true, 339), (81, true, 226), (83, true, 64), (84, true, 134), (86, true, 534), (87, true, 427), (88, true, 195), (89, true, 452), (90, true, 119), (91, true, 107), (92, true, 220), (93, true, 107), (94, true, 119), (95, true, 6), (97, true, 6), (98, true, 226), (99, true, 339), (100, true, 226), (101, true, 113), (102, true, 119), (103, true, 220), (104, true, 226), (105, true, 6), (107, true, 107), (109, true, 195), (110, false, 396), (111, true, 534), (112, true, 195), (113, false, 2475)])
    (bcert := [(1126, false, 339), (1134, false, 339), (1142, false, 339), (1158, false, 339), (1166, false, 339), (1188, false, 333), (1189, false, 333), (1190, false, 220), (1192, false, 333), (1193, false, 226), (1196, false, 333), (1197, false, 327), (1198, false, 220), (1204, false, 333), (1206, false, 220), (1208, false, 107), (1220, false, 333), (1221, false, 333), (1222, false, 214), (1224, false, 226), (1225, false, 226), (1228, false, 327), (1229, false, 327), (1230, false, 214), (1252, false, 232), (1253, false, 232), (1254, false, 119), (1256, false, 232), (1257, false, 125), (1260, false, 232), (1261, false, 232), (1262, false, 119), (1268, false, 232), (1270, false, 119), (1284, false, 232), (1285, false, 232), (1286, false, 119), (1288, false, 125), (1289, false, 125), (1292, false, 232), (1293, false, 232), (1294, false, 119), (1316, false, 113), (1317, false, 107), (1320, false, 107), (1324, false, 113), (1325, false, 107), (1332, false, 113), (1348, false, 107), (1349, false, 107), (1356, false, 107), (1357, false, 107)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

