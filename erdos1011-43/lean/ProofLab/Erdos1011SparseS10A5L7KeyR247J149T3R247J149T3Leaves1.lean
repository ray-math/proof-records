import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T3R247J149T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse1)
    (cert := [(14, true, 1), (73, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (199, true, 1), (234, false, 1), (235, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse1)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (7, true, 10), (9, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (22, true, 4), (33, true, 5), (36, true, 4), (40, true, 5), (43, true, 5), (46, true, 4), (47, true, 4), (50, true, 4), (53, true, 4), (55, true, 2), (56, true, 12), (68, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 20), (84, true, 80), (87, true, 5), (90, true, 4), (95, true, 10), (98, true, 5), (105, true, 5), (108, true, 4), (110, true, 2), (111, true, 2), (113, true, 4), (116, true, 4), (117, true, 14), (132, true, 5), (133, true, 4), (135, true, 4), (136, true, 10), (137, true, 5), (140, true, 4), (142, true, 4), (144, true, 14), (147, true, 5), (152, true, 5), (153, true, 10), (156, true, 5), (158, true, 10), (161, true, 5), (164, true, 4), (168, true, 4), (169, true, 14), (171, true, 4), (174, true, 8), (175, true, 6), (180, true, 4), (182, true, 14), (185, true, 2), (186, true, 10), (187, true, 2), (194, true, 4), (195, true, 1), (197, true, 10), (198, true, 6), (199, true, 10), (200, true, 10), (230, true, 10), (232, false, 80), (233, false, 10), (234, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (9, true, 10), (10, true, 10), (14, true, 10), (15, true, 10), (23, true, 2), (32, true, 5), (35, true, 2), (41, true, 5), (43, true, 5), (46, true, 2), (48, true, 2), (50, true, 2), (54, true, 2), (55, true, 4), (57, true, 8), (69, true, 10), (70, true, 5), (71, true, 10), (84, true, 40), (87, true, 5), (90, true, 2), (95, true, 5), (99, true, 5), (103, true, 5), (108, true, 2), (110, true, 2), (113, true, 2), (116, true, 2), (117, true, 2), (118, true, 6), (119, true, 4), (131, true, 5), (133, true, 2), (135, true, 2), (137, true, 5), (138, true, 10), (140, true, 2), (143, true, 2), (144, true, 12), (146, true, 5), (152, true, 10), (154, true, 5), (157, true, 5), (158, true, 5), (161, true, 5), (162, true, 5), (164, true, 2), (167, true, 2), (169, true, 12), (171, true, 2), (173, true, 6), (175, true, 6), (178, true, 2), (182, true, 12), (186, true, 2), (187, true, 10), (194, true, 2), (195, true, 3), (196, true, 10), (197, true, 10), (199, true, 8), (200, true, 10), (230, true, 5), (232, false, 40), (233, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse1)
    (cert := [(0, true, 988), (3, true, 984), (4, true, 781), (8, true, 626), (9, true, 915), (11, true, 124), (12, true, 50), (13, true, 984), (14, true, 831), (15, true, 205), (16, true, 153), (17, true, 4), (18, true, 835), (19, true, 310), (20, true, 4), (21, true, 226), (24, true, 153), (25, true, 153), (26, true, 4), (27, true, 157), (28, true, 4), (29, true, 310), (30, true, 157), (31, true, 310), (32, true, 339), (34, true, 4), (36, true, 226), (37, true, 4), (38, true, 4), (39, true, 157), (41, true, 339), (42, true, 4), (43, true, 339), (44, true, 157), (45, true, 4), (46, true, 226), (47, true, 226), (49, true, 4), (51, true, 226), (52, true, 4), (53, true, 226), (56, true, 226), (57, true, 678), (58, true, 4), (59, true, 157), (60, true, 4), (61, true, 4), (62, true, 157), (63, true, 4), (64, true, 26), (65, true, 131), (66, true, 4), (67, true, 157), (72, true, 157), (78, true, 30), (79, true, 127), (85, true, 678), (86, true, 4905), (88, true, 339), (89, true, 4), (91, true, 226), (92, true, 4), (93, true, 1141), (94, true, 3716), (95, true, 984), (96, true, 4), (97, true, 157), (98, true, 339), (100, true, 4), (101, true, 3567), (102, true, 2732), (104, true, 339), (106, true, 157), (107, true, 4), (109, true, 226), (110, true, 226), (112, true, 4), (114, true, 226), (115, true, 4), (116, true, 226), (118, true, 904), (120, true, 4), (121, true, 157), (122, true, 4), (123, true, 4), (124, true, 157), (125, true, 4), (126, true, 157), (127, true, 4), (128, true, 157), (129, true, 157), (130, true, 157), (132, true, 339), (134, true, 226), (135, true, 226), (136, true, 645), (138, true, 372), (139, true, 226), (141, true, 4), (142, true, 226), (145, true, 904), (146, true, 339), (148, true, 4), (149, true, 4), (150, true, 157), (151, true, 711), (153, true, 306), (155, true, 4), (156, true, 339), (159, true, 58), (160, true, 157), (162, true, 802), (163, true, 157), (165, true, 226), (166, true, 4), (167, true, 226), (170, true, 904), (172, true, 226), (175, true, 678), (176, true, 226), (177, true, 4), (179, true, 226), (181, true, 226), (183, true, 678), (184, true, 4), (185, true, 904), (188, true, 4), (189, true, 157), (190, true, 4), (191, true, 4), (192, true, 4), (193, true, 157), (194, true, 226), (195, true, 113), (196, true, 988), (197, true, 988), (198, true, 1141), (199, true, 1141), (200, true, 678), (201, true, 4), (202, true, 153), (203, true, 835), (204, true, 153), (205, true, 153), (206, true, 153), (207, true, 153), (208, true, 153), (209, true, 153), (210, true, 153), (211, true, 153), (212, true, 153), (213, true, 153), (214, true, 153), (215, true, 153), (216, true, 153), (217, true, 153), (218, true, 153), (219, true, 153), (220, true, 153), (221, true, 153), (222, true, 153), (223, true, 153), (224, true, 153), (225, true, 153), (226, true, 153), (227, true, 153), (228, true, 153), (229, false, 2732), (230, true, 5841), (231, true, 3567), (232, true, 678), (236, false, 988), (237, false, 4905)])
    (bcert := [(1132, false, 153), (1133, false, 153), (1134, false, 153), (1164, false, 153), (1166, false, 153), (1198, false, 153), (1260, false, 153), (1380, false, 153), (1381, false, 153), (1382, false, 153), (1384, false, 153), (1388, false, 153), (1389, false, 153), (1390, false, 153), (1396, false, 153), (1400, false, 153), (1412, false, 153), (1414, false, 153), (1420, false, 153), (1422, false, 153), (1444, false, 153), (1446, false, 153), (1452, false, 153), (1454, false, 153), (1508, false, 153), (1512, false, 153), (1516, false, 153), (1524, false, 153), (1528, false, 153), (1636, false, 153), (1637, false, 153), (1638, false, 153), (1640, false, 153), (1644, false, 153), (1645, false, 153), (1646, false, 153), (1652, false, 153), (1656, false, 153), (1668, false, 153), (1670, false, 153), (1676, false, 153), (1678, false, 153), (1700, false, 153), (1702, false, 153), (1708, false, 153), (1710, false, 153), (1764, false, 153), (1768, false, 153), (1772, false, 153), (1780, false, 153), (1784, false, 153), (1892, false, 153), (1893, false, 153), (1894, false, 153), (1896, false, 153), (1900, false, 153), (1901, false, 153), (1902, false, 153), (1908, false, 153), (1912, false, 153), (1924, false, 153), (1926, false, 153), (1932, false, 153), (1934, false, 153), (1956, false, 153), (1958, false, 153), (1964, false, 153), (1966, false, 153), (2020, false, 153), (2024, false, 153), (2028, false, 153), (2036, false, 153), (2040, false, 153)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

