import ProofLab.Erdos1011SparseS8L5TreeProbeR61J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse0)
    (cert := [(0, true, 81), (1, true, 6), (3, true, 92), (5, true, 83), (6, true, 17), (8, true, 71), (9, true, 6), (10, true, 12), (13, true, 18), (16, true, 18), (18, true, 6), (19, true, 6), (20, true, 6), (22, true, 6), (23, true, 151), (24, true, 157), (26, true, 18), (27, true, 9), (28, true, 9), (29, true, 362), (35, true, 18), (37, true, 11), (39, true, 80), (40, true, 11), (42, true, 29), (43, true, 18), (46, true, 5), (47, true, 8), (49, true, 23), (50, true, 18), (52, true, 36), (54, true, 6), (56, true, 18), (59, true, 87), (60, true, 29), (62, true, 47), (64, true, 69), (65, true, 17), (68, true, 86), (69, true, 17), (70, true, 9), (72, true, 92), (73, true, 81), (74, true, 6), (75, true, 152), (79, true, 6), (82, true, 11), (83, true, 80), (84, true, 11), (85, true, 11), (86, true, 6), (87, true, 69), (88, true, 11), (89, true, 11), (90, true, 69), (91, true, 17), (92, true, 86), (93, true, 17), (94, true, 69), (95, true, 3), (96, true, 80), (97, true, 6), (99, true, 66), (101, true, 3), (102, true, 11), (104, false, 151), (105, false, 157), (106, false, 362)])
    (bcert := [(1126, false, 83), (1134, false, 83), (1142, false, 83), (1158, false, 83), (1166, false, 80), (1188, false, 149), (1189, false, 149), (1190, false, 80), (1192, false, 149), (1193, false, 138), (1196, false, 149), (1197, false, 83), (1198, false, 80), (1204, false, 149), (1206, false, 80), (1208, false, 140), (1220, false, 149), (1221, false, 149), (1222, false, 11), (1224, false, 138), (1225, false, 138), (1228, false, 83), (1229, false, 83), (1230, false, 11), (1236, false, 129), (1240, false, 129), (1252, false, 72), (1253, false, 72), (1254, false, 3), (1256, false, 72), (1257, false, 61), (1260, false, 72), (1261, false, 69), (1262, false, 3), (1268, false, 72), (1270, false, 3), (1284, false, 72), (1285, false, 72), (1286, false, 3), (1288, false, 61), (1289, false, 61), (1292, false, 69), (1293, false, 69), (1316, false, 69), (1324, false, 69), (1332, false, 69)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse0)
    (cert := [(0, true, 18), (1, true, 2), (3, true, 106), (5, true, 20), (6, true, 6), (8, true, 18), (9, true, 2), (10, true, 4), (12, true, 4), (14, true, 4), (16, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 4), (23, true, 134), (24, true, 22), (26, true, 4), (27, true, 2), (28, true, 2), (30, true, 86), (31, true, 84), (35, true, 6), (38, true, 20), (41, true, 6), (45, true, 4), (46, true, 6), (47, true, 2), (49, true, 2), (50, true, 4), (52, true, 10), (55, true, 6), (57, true, 22), (60, true, 6), (62, true, 12), (63, true, 16), (66, true, 20), (70, true, 1), (71, true, 2), (72, true, 22), (73, true, 18), (74, true, 2), (75, true, 36), (76, true, 4), (79, true, 4), (83, true, 20), (87, true, 16), (90, true, 16), (92, true, 20), (94, true, 20), (96, true, 16), (99, true, 16), (102, true, 4), (104, false, 134), (105, false, 22), (106, true, 86), (107, false, 84)])
    (bcert := [(1126, false, 16), (1134, false, 16), (1142, false, 16), (1158, false, 16), (1166, false, 16), (1188, false, 36), (1189, false, 36), (1190, false, 16), (1192, false, 36), (1193, false, 32), (1196, false, 36), (1197, false, 20), (1198, false, 16), (1204, false, 36), (1206, false, 16), (1208, false, 36), (1220, false, 36), (1221, false, 36), (1224, false, 32), (1225, false, 32), (1228, false, 20), (1229, false, 20), (1236, false, 32), (1240, false, 32), (1252, false, 20), (1253, false, 20), (1256, false, 20), (1257, false, 16), (1260, false, 20), (1261, false, 20), (1268, false, 20), (1272, false, 4), (1284, false, 20), (1285, false, 20), (1288, false, 16), (1289, false, 16), (1292, false, 20), (1293, false, 20), (1316, false, 20), (1317, false, 4), (1320, false, 4), (1324, false, 20), (1325, false, 4), (1332, false, 20), (1336, false, 4), (1348, false, 4), (1349, false, 4), (1356, false, 4), (1357, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse0)
    (cert := [(0, true, 26), (1, true, 22), (2, true, 8), (5, true, 6), (6, true, 26), (7, true, 16), (8, true, 16), (9, true, 24), (11, true, 2), (14, true, 12), (15, true, 12), (18, true, 16), (19, true, 8), (23, true, 97), (24, true, 17), (26, true, 12), (28, true, 12), (30, true, 24), (32, true, 24), (33, true, 28), (35, true, 24), (41, true, 24), (45, true, 12), (46, true, 20), (49, true, 16), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 12), (55, true, 24), (58, true, 24), (60, true, 24), (62, true, 49), (67, true, 2), (69, true, 1), (71, true, 12), (72, true, 26), (73, true, 26), (74, true, 24), (75, true, 6), (89, true, 1), (92, true, 2), (93, true, 1), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 1), (100, true, 1), (102, true, 1), (103, true, 1), (104, false, 97), (105, false, 17), (106, true, 24), (107, true, 52)])
    (bcert := [(1126, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1166, false, 4), (1174, false, 2), (1188, false, 4), (1189, false, 4), (1190, false, 2), (1192, false, 4), (1193, false, 2), (1196, false, 4), (1197, false, 4), (1198, false, 2), (1204, false, 4), (1206, false, 2), (1208, false, 2), (1220, false, 4), (1221, false, 2), (1222, false, 2), (1224, false, 2), (1225, false, 1), (1228, false, 4), (1229, false, 2), (1230, false, 2), (1236, false, 2), (1240, false, 1), (1252, false, 4), (1253, false, 4), (1254, false, 2), (1256, false, 4), (1257, false, 2), (1260, false, 4), (1261, false, 4), (1262, false, 2), (1268, false, 4), (1270, false, 2), (1272, false, 2), (1284, false, 4), (1285, false, 2), (1286, false, 2), (1288, false, 2), (1289, false, 1), (1292, false, 4), (1293, false, 2), (1294, false, 2), (1300, false, 2), (1304, false, 1), (1316, false, 2), (1317, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1332, false, 2), (1348, false, 2), (1356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t2_sparse0)
    (cert := [(0, true, 76), (3, true, 74), (4, true, 6), (5, true, 74), (6, true, 6), (9, true, 6), (10, true, 12), (12, true, 1), (13, true, 8), (14, true, 10), (16, true, 18), (17, true, 1), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 1), (22, true, 3), (23, true, 146), (25, true, 6), (26, true, 18), (27, true, 8), (28, true, 10), (29, true, 332), (34, true, 2), (35, true, 18), (36, true, 4), (39, true, 68), (41, true, 18), (44, true, 18), (48, true, 30), (49, true, 6), (50, true, 18), (52, true, 36), (56, true, 18), (59, true, 88), (61, true, 18), (62, true, 36), (64, true, 70), (68, true, 70), (70, true, 9), (72, true, 76), (73, true, 76), (74, true, 6), (75, true, 137), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 3), (80, true, 2), (81, true, 4), (83, true, 68), (87, true, 70), (90, true, 70), (92, true, 70), (94, true, 70), (96, true, 67), (98, true, 2), (99, true, 66), (101, true, 2), (104, false, 146), (105, true, 6), (106, false, 332)])
    (bcert := [(1126, false, 67), (1134, false, 67), (1142, false, 67), (1158, false, 67), (1166, false, 65), (1188, false, 137), (1189, false, 137), (1190, false, 67), (1192, false, 137), (1193, false, 137), (1196, false, 137), (1197, false, 71), (1198, false, 67), (1204, false, 137), (1206, false, 67), (1208, false, 133), (1220, false, 137), (1221, false, 137), (1224, false, 137), (1225, false, 137), (1228, false, 71), (1229, false, 71), (1236, false, 133), (1240, false, 133), (1252, false, 70), (1253, false, 70), (1256, false, 70), (1257, false, 70), (1260, false, 70), (1261, false, 66), (1268, false, 70), (1272, false, 4), (1284, false, 70), (1285, false, 70), (1288, false, 70), (1289, false, 70), (1292, false, 66), (1293, false, 66), (1300, false, 4), (1304, false, 4), (1316, false, 70), (1324, false, 70), (1332, false, 70)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

