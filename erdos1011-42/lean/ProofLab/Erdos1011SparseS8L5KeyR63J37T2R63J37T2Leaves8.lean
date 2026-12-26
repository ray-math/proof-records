import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse8)
    (cert := [(0, true, 2), (1, true, 30), (2, true, 28), (4, true, 30), (6, true, 18), (8, true, 30), (9, true, 30), (10, true, 30), (17, true, 20), (18, true, 20), (20, true, 10), (21, true, 20), (24, true, 10), (25, true, 12), (31, true, 30), (32, true, 118), (33, true, 20), (35, true, 10), (36, true, 102), (39, true, 10), (40, true, 30), (41, true, 12), (47, true, 50), (49, true, 12), (50, true, 10), (51, true, 10), (52, true, 30), (55, true, 40), (57, true, 50), (60, true, 40), (61, true, 12), (64, true, 12), (66, true, 6), (67, true, 6), (68, true, 30), (70, true, 2), (76, true, 2), (79, true, 2), (80, true, 3), (82, true, 10), (85, true, 30), (86, true, 30), (111, true, 30), (112, false, 138), (113, true, 30), (114, false, 122)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse8)
    (cert := [(0, true, 56), (4, true, 150), (6, true, 6), (9, true, 116), (10, true, 116), (12, true, 94), (13, true, 12), (14, true, 22), (17, true, 16), (18, true, 16), (20, true, 10), (21, true, 16), (22, true, 10), (25, true, 22), (31, true, 118), (32, true, 572), (33, true, 16), (35, true, 10), (37, true, 54), (38, true, 10), (40, true, 480), (41, true, 22), (42, true, 452), (45, true, 2), (46, true, 4), (47, true, 38), (48, true, 22), (50, true, 10), (51, true, 458), (52, true, 144), (53, true, 22), (54, true, 10), (55, true, 32), (56, true, 38), (59, true, 126), (61, true, 22), (63, true, 122), (64, true, 22), (66, true, 38), (68, true, 6), (69, true, 122), (71, true, 140), (72, true, 122), (73, true, 124), (77, true, 16), (78, true, 5), (81, true, 6), (84, true, 56), (85, true, 150), (86, true, 22), (88, true, 246), (90, true, 2), (91, true, 4), (92, true, 32), (93, true, 94), (94, true, 122), (95, true, 122), (96, true, 124), (97, true, 122), (98, true, 124), (100, true, 120), (101, true, 124), (102, true, 2), (103, true, 2), (104, true, 30), (108, true, 92), (109, true, 2), (110, true, 574), (111, true, 118), (112, false, 588), (113, true, 480), (114, true, 38), (115, false, 452)])
    (bcert := [(1188, false, 126), (1189, false, 126), (1190, false, 126), (1192, false, 126), (1193, false, 124), (1196, false, 126), (1197, false, 94), (1198, false, 126), (1204, false, 126), (1206, false, 34), (1208, false, 124), (1220, false, 126), (1221, false, 124), (1222, false, 2), (1224, false, 126), (1225, false, 124), (1228, false, 2), (1230, false, 2), (1236, false, 124), (1240, false, 124), (1252, false, 122), (1253, false, 122), (1254, false, 122), (1256, false, 122), (1257, false, 122), (1260, false, 122), (1261, false, 90), (1262, false, 122), (1268, false, 122), (1270, false, 26), (1272, false, 122), (1284, false, 122), (1285, false, 122), (1288, false, 122), (1289, false, 122), (1300, false, 122), (1304, false, 122), (1316, false, 2), (1320, false, 2), (1348, false, 2), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse8)
    (cert := [(0, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (7, true, 2), (9, true, 2), (17, true, 1), (18, true, 1), (21, true, 1), (26, true, 6), (31, true, 2), (32, true, 5), (33, true, 1), (37, true, 1), (40, true, 2), (41, true, 2), (43, true, 8), (47, true, 3), (48, true, 2), (50, true, 7), (51, true, 1), (52, true, 1), (55, true, 2), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 2), (62, true, 2), (65, true, 2), (68, true, 4), (70, true, 1), (74, true, 1), (81, true, 1), (84, true, 2), (85, true, 2), (86, true, 1), (110, true, 6), (111, true, 2), (112, false, 6), (113, true, 2), (115, true, 8), (116, false, 2), (117, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse8)
    (cert := [(0, true, 832), (3, true, 4), (4, true, 844), (6, true, 519), (7, true, 712), (9, true, 724), (11, true, 96), (15, true, 36), (16, true, 24), (17, true, 420), (18, true, 420), (19, true, 96), (20, true, 140), (21, true, 420), (23, true, 140), (27, true, 724), (28, true, 832), (29, true, 96), (30, true, 12), (31, true, 724), (32, true, 2947), (33, true, 420), (34, true, 96), (35, true, 140), (37, true, 420), (38, true, 140), (40, true, 832), (41, true, 181), (44, true, 96), (46, true, 12), (47, true, 1120), (48, true, 181), (50, true, 292), (51, true, 292), (52, true, 536), (53, true, 108), (55, true, 840), (56, true, 400), (57, true, 400), (58, true, 320), (59, true, 852), (61, true, 181), (64, true, 181), (66, true, 362), (67, true, 519), (70, true, 108), (73, true, 24), (75, true, 12), (80, true, 70), (82, true, 181), (83, true, 99), (84, true, 736), (85, true, 712), (86, true, 696), (87, true, 96), (88, true, 36), (89, true, 12), (91, true, 12), (92, true, 12), (93, true, 12), (96, true, 12), (98, true, 24), (99, true, 12), (100, true, 12), (101, true, 12), (104, true, 12), (105, true, 12), (106, true, 12), (107, true, 24), (111, true, 724), (112, false, 3367), (113, true, 832), (116, false, 181), (117, true, 1556)])
    (bcert := [(1188, false, 24), (1189, false, 24), (1190, false, 24), (1192, false, 24), (1193, false, 24), (1196, false, 24), (1198, false, 24), (1204, false, 24), (1208, false, 12), (1220, false, 24), (1221, false, 12), (1222, false, 12), (1224, false, 12), (1225, false, 12), (1228, false, 12), (1230, false, 12), (1236, false, 24), (1252, false, 24), (1253, false, 24), (1254, false, 24), (1256, false, 24), (1257, false, 24), (1260, false, 24), (1262, false, 24), (1268, false, 24), (1272, false, 12), (1284, false, 24), (1285, false, 12), (1286, false, 12), (1288, false, 12), (1289, false, 12), (1292, false, 12), (1294, false, 12), (1300, false, 24), (1316, false, 12), (1317, false, 12), (1318, false, 12), (1320, false, 12), (1321, false, 12), (1324, false, 12), (1326, false, 12), (1332, false, 12), (1348, false, 12), (1364, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

