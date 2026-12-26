import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse5

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse5)
    (cert := [(0, true, 7), (2, true, 8), (3, true, 10), (7, true, 5), (8, true, 2), (10, true, 6), (12, true, 8), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 1), (20, true, 7), (23, true, 1), (24, true, 7), (25, true, 5), (29, true, 36), (31, true, 56), (33, true, 8), (38, true, 106), (41, true, 8), (43, true, 8), (46, true, 16), (47, true, 1), (49, true, 1), (51, true, 3), (53, true, 1), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 19), (59, true, 8), (60, true, 8), (61, true, 10), (62, true, 2), (64, true, 4), (65, true, 4), (68, true, 3), (71, true, 8), (73, true, 18), (74, true, 2), (78, true, 17), (80, true, 27), (81, true, 2), (83, true, 12), (84, true, 2), (87, true, 4), (90, true, 6), (91, true, 12), (95, true, 4), (96, true, 8), (97, true, 6), (98, true, 2), (99, true, 9), (104, true, 1), (105, true, 1), (106, true, 3), (107, true, 1), (108, true, 3), (109, true, 2), (110, true, 3), (111, true, 2), (112, true, 2), (113, true, 1), (114, true, 3), (115, true, 2), (116, true, 4), (117, true, 2), (118, true, 4), (119, true, 6), (120, true, 4), (121, true, 3), (122, true, 6), (123, true, 3), (124, true, 2), (125, true, 1), (126, true, 2), (127, true, 18), (128, false, 36), (129, false, 16), (130, false, 56), (131, false, 13), (132, false, 106)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1193, false, 3), (1196, false, 6), (1197, false, 4), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1208, false, 3), (1220, false, 6), (1221, false, 4), (1222, false, 4), (1224, false, 5), (1225, false, 3), (1228, false, 4), (1229, false, 2), (1230, false, 4), (1236, false, 2), (1240, false, 2), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1261, false, 1), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1284, false, 3), (1285, false, 1), (1286, false, 1), (1288, false, 2), (1292, false, 1), (1294, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse5)
    (cert := [(0, true, 14), (2, true, 26), (3, true, 28), (4, true, 2), (6, true, 14), (7, true, 28), (8, true, 14), (10, true, 4), (12, true, 16), (13, true, 14), (18, true, 2), (20, true, 16), (21, true, 2), (22, true, 2), (23, true, 14), (24, true, 2), (25, true, 4), (29, true, 248), (30, true, 2), (31, true, 166), (33, true, 30), (34, true, 2), (36, true, 2), (39, true, 14), (40, true, 30), (42, true, 16), (44, true, 48), (47, true, 14), (54, true, 16), (55, true, 20), (56, true, 16), (57, true, 48), (59, true, 26), (60, true, 26), (61, true, 28), (63, true, 4), (64, true, 8), (65, true, 12), (66, true, 4), (70, true, 16), (72, true, 48), (76, true, 34), (80, true, 66), (82, true, 32), (91, true, 18), (93, true, 2), (95, true, 7), (96, true, 14), (97, true, 16), (98, true, 14), (99, true, 14), (100, true, 14), (102, true, 14), (103, true, 14), (104, true, 14), (108, true, 14), (111, true, 14), (114, true, 14), (116, true, 14), (122, true, 14), (126, true, 14), (127, true, 60), (128, false, 248), (129, false, 34), (130, false, 166), (131, false, 20), (132, true, 14)])
    (bcert := [(1188, false, 14), (1189, false, 14), (1190, false, 14), (1192, false, 14), (1196, false, 14), (1197, false, 14), (1198, false, 14), (1204, false, 14), (1206, false, 14), (1208, false, 14), (1220, false, 14), (1222, false, 14), (1224, false, 14), (1228, false, 14), (1230, false, 14), (1236, false, 14), (1238, false, 14), (1240, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse5)
    (cert := [(0, true, 18), (1, true, 9), (3, true, 15), (5, true, 15), (6, true, 5), (7, true, 12), (8, true, 6), (11, true, 6), (13, true, 6), (15, true, 1), (16, true, 1), (17, true, 1), (19, true, 6), (23, true, 6), (26, true, 21), (27, true, 21), (28, true, 15), (29, true, 66), (31, true, 87), (33, true, 9), (40, true, 9), (42, true, 6), (45, true, 15), (47, true, 3), (54, true, 6), (55, true, 6), (56, true, 6), (58, true, 18), (59, true, 15), (60, true, 15), (61, true, 15), (65, true, 6), (68, true, 3), (71, true, 6), (72, true, 18), (76, true, 12), (79, true, 24), (82, true, 12), (85, true, 3), (88, true, 3), (91, true, 9), (95, true, 3), (96, true, 24), (97, true, 30), (98, true, 6), (99, true, 9), (100, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (108, true, 6), (110, true, 3), (111, true, 6), (114, true, 6), (116, true, 6), (118, true, 3), (119, true, 3), (120, true, 3), (121, true, 3), (122, true, 6), (123, true, 3), (126, true, 6), (127, true, 39), (128, false, 66), (129, false, 27), (130, false, 87), (131, true, 36)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1196, false, 6), (1197, false, 6), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1208, false, 3), (1220, false, 6), (1222, false, 6), (1224, false, 6), (1228, false, 6), (1230, false, 6), (1236, false, 3), (1238, false, 3), (1240, false, 3), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1261, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1284, false, 3), (1286, false, 3), (1288, false, 3), (1292, false, 3), (1294, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse5)
    (cert := [(0, true, 5), (1, true, 1), (2, true, 6), (3, true, 7), (7, true, 3), (9, true, 1), (10, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 2), (18, true, 1), (21, true, 1), (22, true, 1), (29, true, 24), (30, true, 1), (32, true, 1), (34, true, 1), (35, true, 30), (37, true, 2), (44, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (55, true, 3), (57, true, 4), (59, true, 6), (60, true, 6), (61, true, 7), (63, true, 2), (65, true, 3), (67, true, 2), (69, true, 4), (72, true, 4), (75, true, 1), (77, true, 1), (79, true, 6), (82, true, 3), (86, true, 4), (89, true, 4), (92, true, 5), (94, true, 1), (96, true, 5), (97, true, 7), (98, true, 1), (99, true, 6), (101, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (110, true, 4), (111, true, 2), (114, true, 2), (116, true, 2), (118, true, 4), (119, true, 4), (120, true, 4), (121, true, 2), (122, true, 4), (123, true, 4), (126, true, 2), (127, true, 16), (128, false, 24), (129, false, 2), (130, true, 1), (131, false, 31)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 2), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1220, false, 4), (1221, false, 2), (1222, false, 4), (1224, false, 4), (1225, false, 2), (1228, false, 4), (1229, false, 2), (1230, false, 4), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1286, false, 2), (1288, false, 2), (1292, false, 2), (1294, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

