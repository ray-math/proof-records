import ProofLab.Erdos1011SparseS9A5L5B3R127J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse0)
    (cert := [(0, true, 13760), (3, true, 9884), (6, true, 2344), (7, true, 15262), (10, true, 1502), (11, true, 1502), (12, true, 12498), (13, true, 10996), (14, true, 10996), (15, true, 2122), (16, true, 1502), (17, true, 2764), (18, true, 1502), (19, true, 2764), (21, true, 9122), (23, true, 1502), (24, true, 1442), (25, true, 1322), (26, true, 3996), (27, true, 3996), (28, true, 3996), (29, true, 1874), (31, true, 7248), (32, true, 1382), (33, true, 1262), (34, true, 9122), (36, true, 1382), (37, true, 1262), (38, true, 1382), (39, true, 1262), (40, true, 153994), (42, true, 3996), (45, true, 120), (46, true, 3996), (47, true, 3996), (50, true, 120), (51, true, 9242), (54, true, 1502), (55, true, 1382), (56, true, 120), (57, true, 9242), (60, true, 1502), (61, true, 1382), (62, true, 9242), (66, true, 9122), (67, true, 22360), (71, true, 1502), (72, true, 1382), (73, true, 9884), (75, true, 7230), (76, true, 9242), (79, true, 1892), (80, true, 7540), (81, true, 7682), (84, true, 7992), (85, true, 8382), (86, true, 8382), (87, true, 350), (88, true, 7992), (90, true, 9242), (93, true, 7248), (95, true, 1874), (97, true, 22360), (101, true, 1502), (102, true, 1382), (104, true, 9242), (106, true, 3748), (108, true, 5374), (109, true, 22360), (114, true, 1502), (115, true, 1382), (116, true, 3748), (118, true, 5374), (120, true, 22360), (124, true, 10996), (127, true, 248), (128, true, 10996), (129, true, 3996), (131, true, 2563), (132, true, 13760), (133, true, 13760), (134, true, 6140), (135, true, 15262), (136, true, 15262), (137, true, 10996), (138, true, 1502), (139, true, 1382), (140, true, 1262), (141, true, 1382), (142, true, 1262), (143, true, 1382), (144, true, 1262), (145, true, 120), (146, true, 120), (147, true, 120), (148, true, 1502), (149, true, 1382), (150, true, 120), (151, true, 120), (152, true, 1502), (153, true, 1382), (154, true, 120), (155, true, 120), (156, true, 1502), (157, true, 1382), (158, true, 120), (159, true, 120), (160, true, 120), (161, true, 1502), (162, true, 1382), (163, true, 120), (164, true, 120), (165, true, 1502), (166, true, 1382), (167, true, 120), (168, true, 120), (169, true, 1382), (170, true, 1382), (171, true, 1502), (172, false, 9122), (173, false, 9122), (174, false, 22240), (177, false, 153994)])
    (bcert := [(1252, false, 1502), (1253, false, 1502), (1254, false, 1502), (1256, false, 1502), (1260, false, 1502), (1261, false, 120), (1262, false, 1502), (1268, false, 1502), (1270, false, 1502), (1272, false, 120), (1284, false, 1502), (1286, false, 120), (1288, false, 1502), (1292, false, 120), (1294, false, 120), (1300, false, 120), (1304, false, 120), (1316, false, 1502), (1318, false, 120), (1320, false, 1502), (1324, false, 120), (1326, false, 120), (1332, false, 120), (1336, false, 120), (1348, false, 1502), (1350, false, 120), (1352, false, 1502), (1356, false, 120), (1358, false, 120), (1364, false, 120), (1368, false, 120), (1380, false, 1382), (1381, false, 1382), (1382, false, 1382), (1384, false, 1382), (1388, false, 1382), (1390, false, 1382), (1396, false, 1382), (1398, false, 1382), (1412, false, 1382), (1416, false, 1382), (1444, false, 1382), (1448, false, 1382), (1476, false, 1382), (1480, false, 1382), (1508, false, 1382), (1509, false, 1382), (1510, false, 1382), (1512, false, 1382), (1516, false, 1382), (1518, false, 1382), (1524, false, 1382), (1526, false, 1382), (1540, false, 1382), (1544, false, 1382), (1572, false, 1382), (1576, false, 1382), (1604, false, 1382), (1608, false, 1382)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse0)
    (cert := [(0, true, 50), (5, true, 160), (8, true, 160), (9, true, 160), (12, true, 160), (13, true, 160), (14, true, 160), (15, true, 30), (20, true, 110), (26, true, 80), (27, true, 80), (28, true, 80), (29, true, 60), (30, true, 50), (35, true, 110), (41, true, 160), (42, true, 80), (43, true, 1700), (46, true, 80), (47, true, 80), (52, true, 110), (58, true, 110), (64, true, 110), (65, true, 110), (68, true, 300), (73, true, 114), (74, true, 114), (75, true, 42), (78, true, 110), (79, true, 114), (80, true, 114), (81, true, 42), (82, true, 34), (83, true, 194), (85, true, 80), (86, true, 80), (87, true, 110), (88, true, 160), (89, true, 10), (91, true, 100), (94, true, 110), (98, true, 300), (105, true, 110), (107, true, 110), (111, true, 300), (116, true, 60), (118, true, 50), (119, true, 90), (121, true, 160), (123, true, 50), (124, true, 300), (129, true, 80), (131, true, 15), (132, true, 160), (133, true, 160), (136, true, 160), (172, false, 110), (173, false, 110), (174, false, 300), (177, true, 160), (178, false, 1700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse0)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (22, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (31, true, 5), (34, true, 5), (41, true, 10), (42, true, 5), (44, true, 10), (46, true, 5), (47, true, 5), (48, true, 75), (53, true, 5), (59, true, 5), (63, true, 5), (66, true, 5), (69, true, 15), (73, true, 6), (74, true, 6), (75, true, 3), (77, true, 5), (79, true, 6), (80, true, 6), (81, true, 3), (82, true, 1), (83, true, 11), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 10), (92, true, 5), (95, true, 5), (99, true, 5), (100, true, 10), (103, true, 5), (106, true, 5), (112, true, 10), (113, true, 5), (117, true, 5), (121, true, 15), (126, true, 15), (129, true, 5), (134, true, 10), (135, true, 10), (136, true, 5), (137, true, 10), (172, false, 5), (173, false, 5), (174, false, 15), (177, true, 10), (178, true, 10), (179, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse0)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (26, true, 5), (27, true, 5), (28, true, 5), (41, true, 10), (42, true, 5), (44, true, 10), (46, true, 5), (47, true, 5), (49, true, 10), (70, true, 10), (73, true, 6), (74, true, 6), (75, true, 3), (79, true, 6), (80, true, 6), (81, true, 3), (82, true, 1), (83, true, 11), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 10), (96, true, 10), (110, true, 10), (122, true, 10), (125, true, 10), (130, true, 5), (134, true, 10), (135, true, 10), (136, true, 10), (137, true, 10), (174, false, 10), (177, true, 10), (178, true, 10), (179, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

