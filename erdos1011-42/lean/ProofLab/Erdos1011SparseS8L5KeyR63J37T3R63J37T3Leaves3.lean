import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse3)
    (cert := [(0, true, 1), (1, true, 4), (2, true, 3), (3, true, 4), (4, true, 2), (7, true, 2), (9, true, 4), (16, true, 1), (18, true, 1), (20, true, 1), (24, true, 4), (25, true, 4), (26, true, 4), (35, true, 16), (37, true, 1), (39, true, 4), (41, true, 1), (44, true, 1), (48, true, 4), (57, true, 4), (59, true, 2), (60, true, 3), (64, true, 4), (66, true, 3), (67, true, 2), (70, true, 1), (72, true, 1), (74, true, 2), (75, true, 3), (76, true, 2), (83, true, 4), (88, true, 4), (90, true, 8), (93, true, 1), (103, true, 1), (105, true, 1), (107, true, 1), (109, true, 4), (110, true, 4), (135, true, 4), (137, false, 16), (138, true, 8), (139, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse3)
    (cert := [(0, true, 15), (3, true, 23), (6, true, 9), (7, true, 19), (9, true, 10), (10, true, 11), (12, true, 7), (13, true, 1), (14, true, 2), (15, true, 2), (16, true, 11), (17, true, 4), (18, true, 11), (20, true, 11), (22, true, 4), (26, true, 26), (28, true, 4), (36, true, 157), (37, true, 11), (41, true, 11), (43, true, 75), (49, true, 11), (50, true, 11), (52, true, 4), (56, true, 4), (57, true, 113), (58, true, 142), (59, true, 2), (60, true, 8), (61, true, 23), (63, true, 26), (67, true, 8), (68, true, 25), (70, true, 10), (71, true, 12), (75, true, 33), (78, true, 22), (80, true, 4), (82, true, 26), (85, true, 11), (87, true, 11), (89, true, 48), (94, true, 15), (98, true, 4), (101, true, 4), (104, true, 15), (105, true, 11), (108, true, 15), (109, true, 23), (110, true, 11), (112, true, 4), (113, true, 4), (115, true, 4), (116, true, 4), (117, true, 4), (121, true, 4), (122, true, 4), (123, true, 4), (124, true, 4), (125, true, 4), (126, true, 4), (127, true, 4), (128, true, 4), (129, true, 4), (130, true, 4), (132, true, 4), (133, true, 4), (134, true, 4), (135, true, 113), (136, false, 142), (137, true, 157), (138, false, 86)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1220, false, 4), (1222, false, 4), (1224, false, 4), (1228, false, 4), (1230, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1324, false, 4), (1325, false, 4), (1326, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse3)
    (cert := [(0, true, 5), (3, true, 7), (6, true, 2), (7, true, 5), (9, true, 3), (10, true, 3), (12, true, 2), (14, true, 1), (15, true, 1), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (26, true, 8), (28, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (36, true, 47), (37, true, 2), (41, true, 2), (44, true, 24), (49, true, 3), (50, true, 3), (57, true, 72), (58, true, 44), (59, true, 3), (60, true, 5), (63, true, 8), (66, true, 5), (67, true, 3), (70, true, 2), (72, true, 2), (73, true, 21), (77, true, 4), (79, true, 2), (82, true, 8), (85, true, 3), (87, true, 3), (89, true, 14), (93, true, 1), (94, true, 3), (97, true, 2), (100, true, 2), (103, true, 4), (105, true, 2), (107, true, 1), (108, true, 5), (109, true, 7), (110, true, 3), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (129, true, 2), (130, true, 2), (131, true, 2), (132, true, 2), (134, true, 2), (135, true, 72), (136, false, 44), (137, true, 47), (138, true, 22), (139, false, 29)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1286, false, 2), (1288, false, 2), (1292, false, 2), (1294, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse3)
    (cert := [(0, true, 32), (3, true, 32), (4, true, 4), (5, true, 30), (6, true, 18), (7, true, 26), (8, true, 30), (9, true, 12), (11, true, 30), (14, true, 2), (17, true, 30), (19, true, 2), (22, true, 30), (23, true, 2), (24, true, 30), (26, true, 60), (27, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (36, true, 180), (38, true, 420), (40, true, 30), (42, true, 2), (45, true, 30), (46, true, 2), (47, true, 30), (49, true, 60), (51, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (57, true, 182), (58, true, 150), (59, true, 30), (62, true, 30), (65, true, 60), (66, true, 30), (69, true, 2), (74, true, 32), (75, true, 32), (81, true, 30), (82, true, 60), (84, true, 2), (86, true, 60), (91, true, 90), (92, true, 2), (93, true, 24), (95, true, 8), (96, true, 2), (99, true, 2), (102, true, 30), (106, true, 15), (108, true, 32), (109, true, 2), (110, true, 30), (111, true, 2), (135, true, 182), (136, false, 180), (137, true, 180), (139, true, 34), (140, false, 420)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

