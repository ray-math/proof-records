import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse1)
    (cert := [(0, true, 1), (1, true, 5), (2, true, 1), (3, true, 1), (5, true, 1), (8, true, 1), (9, true, 1), (17, true, 1), (19, true, 1), (22, true, 1), (29, true, 1), (30, true, 4), (32, true, 1), (34, true, 4), (35, true, 1), (36, true, 2), (39, true, 10), (44, true, 2), (51, true, 3), (53, true, 1), (54, true, 1), (57, true, 2), (59, true, 2), (60, true, 1), (61, true, 2), (66, true, 2), (72, true, 2), (75, true, 1), (76, true, 3), (79, true, 1), (88, true, 1), (92, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (124, false, 3), (125, false, 2), (126, true, 1), (127, false, 4), (128, true, 3), (130, false, 2), (131, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse1)
    (cert := [(0, true, 35), (1, true, 250), (2, true, 5), (3, true, 15), (5, true, 18), (6, true, 10), (7, true, 100), (11, true, 5), (13, true, 25), (17, true, 10), (19, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (26, true, 5), (28, true, 5), (29, true, 15), (30, true, 285), (32, true, 10), (34, true, 210), (35, true, 10), (36, true, 75), (40, true, 20), (43, true, 2), (47, true, 30), (50, true, 10), (51, true, 10), (53, true, 2), (56, true, 20), (57, true, 20), (58, true, 20), (61, true, 20), (65, true, 2), (67, true, 5), (68, true, 10), (70, true, 2), (73, true, 6), (74, true, 6), (77, true, 15), (80, true, 22), (82, true, 15), (84, true, 20), (86, true, 2), (89, true, 2), (90, true, 3), (94, true, 35), (95, true, 40), (96, true, 10), (97, true, 40), (99, true, 5), (100, true, 5), (105, true, 20), (108, true, 15), (111, true, 15), (112, true, 20), (113, true, 15), (114, true, 20), (116, true, 20), (117, true, 15), (118, true, 5), (119, true, 20), (123, true, 5), (124, false, 20), (125, false, 2), (126, true, 15), (127, false, 220), (128, true, 275), (129, true, 30), (130, false, 85), (131, true, 20)])
    (bcert := [(1188, false, 20), (1189, false, 20), (1190, false, 20), (1192, false, 20), (1193, false, 15), (1196, false, 20), (1198, false, 20), (1204, false, 20), (1206, false, 20), (1208, false, 15), (1220, false, 20), (1221, false, 15), (1224, false, 20), (1225, false, 15), (1236, false, 15), (1240, false, 15), (1252, false, 25), (1253, false, 25), (1254, false, 25), (1256, false, 25), (1257, false, 25), (1260, false, 25), (1262, false, 25), (1268, false, 25), (1270, false, 20), (1272, false, 25), (1284, false, 25), (1285, false, 25), (1286, false, 5), (1288, false, 25), (1289, false, 25), (1292, false, 5), (1294, false, 5), (1300, false, 25), (1304, false, 25), (1316, false, 5), (1318, false, 5), (1320, false, 5), (1324, false, 5), (1326, false, 5), (1348, false, 5), (1352, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse1)
    (cert := [(0, true, 24), (1, true, 66), (3, true, 8), (4, true, 4), (5, true, 7), (8, true, 15), (10, true, 1), (14, true, 8), (15, true, 1), (16, true, 7), (17, true, 4), (18, true, 1), (19, true, 4), (20, true, 7), (22, true, 4), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 6), (29, true, 8), (30, true, 63), (31, true, 1), (32, true, 4), (33, true, 7), (34, true, 49), (35, true, 4), (37, true, 15), (38, true, 20), (39, true, 151), (41, true, 1), (42, true, 1), (44, true, 9), (45, true, 7), (47, true, 24), (49, true, 1), (50, true, 11), (51, true, 1), (52, true, 1), (53, true, 7), (54, true, 2), (56, true, 16), (57, true, 8), (58, true, 12), (63, true, 8), (64, true, 1), (66, true, 16), (69, true, 9), (72, true, 16), (76, true, 24), (78, true, 9), (81, true, 21), (83, true, 9), (85, true, 9), (88, true, 12), (91, true, 1), (92, true, 3), (94, true, 17), (95, true, 16), (96, true, 8), (97, true, 18), (98, true, 7), (99, true, 7), (101, true, 7), (102, true, 7), (105, true, 16), (107, true, 7), (108, true, 9), (109, true, 7), (110, true, 7), (111, true, 9), (112, true, 16), (113, true, 9), (114, true, 9), (115, true, 7), (116, true, 9), (117, true, 9), (119, true, 9), (122, true, 7), (124, false, 12), (125, false, 9), (126, true, 8), (127, false, 49), (128, true, 59), (129, true, 24), (130, true, 35), (131, false, 151)])
    (bcert := [(1188, false, 9), (1189, false, 9), (1190, false, 9), (1192, false, 9), (1193, false, 9), (1196, false, 9), (1198, false, 9), (1204, false, 9), (1206, false, 9), (1208, false, 9), (1220, false, 9), (1221, false, 2), (1224, false, 2), (1225, false, 2), (1236, false, 9), (1240, false, 2), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1257, false, 9), (1260, false, 9), (1262, false, 9), (1268, false, 9), (1270, false, 9), (1272, false, 9), (1284, false, 9), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 9), (1304, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse1)
    (cert := [(0, true, 12), (1, true, 35), (3, true, 6), (4, true, 4), (5, true, 3), (6, true, 6), (12, true, 6), (17, true, 2), (19, true, 2), (22, true, 2), (29, true, 27), (30, true, 38), (32, true, 2), (34, true, 29), (35, true, 2), (37, true, 12), (38, true, 7), (40, true, 9), (43, true, 6), (46, true, 3), (47, true, 27), (48, true, 18), (50, true, 8), (53, true, 6), (55, true, 6), (57, true, 7), (58, true, 8), (62, true, 2), (63, true, 2), (65, true, 6), (70, true, 2), (71, true, 4), (73, true, 12), (77, true, 6), (80, true, 8), (82, true, 6), (87, true, 2), (92, true, 2), (93, true, 1), (94, true, 12), (95, true, 12), (96, true, 6), (97, true, 9), (103, true, 3), (104, true, 3), (105, true, 6), (106, true, 3), (111, true, 6), (112, true, 6), (113, true, 6), (116, true, 3), (117, true, 6), (120, true, 3), (121, true, 3), (124, false, 11), (125, false, 6), (126, true, 27), (127, false, 29), (128, true, 36), (129, true, 27), (130, true, 19), (131, true, 9), (132, false, 18)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1193, false, 6), (1196, false, 6), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1208, false, 6), (1220, false, 6), (1221, false, 6), (1222, false, 6), (1224, false, 6), (1225, false, 6), (1236, false, 6), (1238, false, 6), (1240, false, 6), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 3), (1284, false, 3), (1285, false, 3), (1286, false, 3), (1288, false, 3), (1289, false, 3), (1300, false, 3), (1302, false, 3), (1304, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

