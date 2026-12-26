import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse3)
    (cert := [(2, true, 2), (3, true, 2), (4, true, 2), (9, true, 2), (10, true, 2), (14, true, 2), (15, true, 2), (20, true, 2), (50, true, 1), (52, true, 1), (62, true, 2), (67, true, 1), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (91, true, 1), (92, true, 1), (108, true, 2), (110, true, 1), (132, true, 1), (134, true, 1), (135, true, 1), (136, true, 1), (138, true, 1), (139, true, 1), (141, true, 1), (142, true, 1), (149, true, 2), (158, true, 2), (166, true, 2), (170, true, 2), (177, true, 2), (181, true, 1), (182, true, 1), (184, true, 2), (196, true, 1), (198, true, 2), (199, true, 2), (200, true, 2), (201, true, 2), (202, true, 2), (203, true, 2), (258, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse3)
    (cert := [(0, true, 2100), (2, true, 1860), (3, true, 75), (4, true, 2175), (7, true, 15), (8, true, 2280), (9, true, 2070), (10, true, 1470), (11, true, 1140), (14, true, 1965), (15, true, 1965), (16, true, 810), (17, true, 105), (18, true, 105), (22, true, 105), (23, true, 105), (24, true, 105), (25, true, 634), (27, true, 105), (28, true, 105), (29, true, 210), (30, true, 105), (31, true, 105), (32, true, 105), (33, true, 210), (34, true, 105), (35, true, 60), (36, true, 150), (37, true, 105), (38, true, 105), (39, true, 105), (40, true, 210), (41, true, 105), (42, true, 210), (43, true, 105), (44, true, 105), (45, true, 105), (46, true, 210), (47, true, 105), (48, true, 30), (49, true, 180), (50, true, 1035), (52, true, 1035), (53, true, 42), (54, true, 592), (55, true, 105), (56, true, 634), (57, true, 105), (58, true, 634), (59, true, 634), (60, true, 634), (62, true, 739), (64, true, 1965), (65, true, 105), (66, true, 300), (68, true, 735), (69, true, 105), (70, true, 105), (71, true, 105), (72, true, 105), (73, true, 105), (74, true, 105), (75, true, 105), (76, true, 105), (77, true, 105), (78, true, 105), (79, true, 105), (80, true, 105), (83, true, 105), (85, true, 105), (86, true, 105), (87, true, 105), (88, true, 1965), (89, true, 16915), (91, true, 1035), (92, true, 1035), (95, true, 634), (97, true, 105), (98, true, 634), (100, true, 105), (102, true, 634), (103, true, 634), (104, true, 634), (106, true, 2704), (109, true, 105), (111, true, 1035), (112, true, 105), (113, true, 105), (114, true, 105), (115, true, 105), (116, true, 105), (117, true, 105), (118, true, 105), (119, true, 105), (120, true, 105), (121, true, 105), (122, true, 105), (123, true, 105), (124, true, 105), (125, true, 105), (126, true, 105), (127, true, 105), (129, true, 634), (132, true, 1035), (133, true, 1965), (135, true, 1140), (138, true, 1035), (139, true, 1035), (141, true, 1035), (142, true, 1035), (143, true, 634), (144, true, 634), (146, true, 634), (149, true, 2704), (151, true, 105), (153, true, 634), (154, true, 634), (156, true, 634), (159, true, 2704), (162, true, 105), (163, true, 634), (165, true, 655), (167, true, 21), (168, true, 1331), (169, true, 697), (170, true, 1965), (171, true, 63), (172, true, 676), (175, true, 2704), (181, true, 1035), (182, true, 315), (183, true, 1440), (184, true, 1140), (185, true, 210), (186, true, 105), (189, true, 105), (190, true, 105), (191, true, 105), (192, true, 105), (193, true, 105), (195, true, 634), (196, true, 401), (198, true, 2175), (199, true, 2175), (200, true, 2280), (201, true, 1646), (202, true, 2280), (203, true, 1965), (204, true, 105), (205, true, 105), (206, true, 105), (207, true, 105), (208, true, 105), (209, true, 105), (210, true, 105), (211, true, 105), (212, true, 105), (213, true, 105), (214, true, 105), (215, true, 105), (216, true, 105), (217, true, 105), (218, true, 105), (219, true, 105), (220, true, 105), (221, true, 105), (222, true, 105), (223, true, 105), (224, true, 105), (225, true, 105), (226, true, 105), (227, true, 105), (228, true, 105), (229, true, 105), (230, true, 105), (231, true, 105), (232, true, 105), (233, true, 105), (234, true, 105), (235, true, 105), (236, true, 105), (237, true, 105), (238, true, 105), (239, true, 105), (240, true, 105), (241, true, 105), (242, true, 105), (243, true, 105), (244, true, 105), (245, true, 105), (246, true, 105), (247, true, 105), (248, true, 105), (249, true, 105), (250, true, 105), (251, true, 105), (252, true, 105), (253, true, 105), (254, true, 105), (255, true, 105), (256, true, 105), (257, true, 1965), (258, false, 16915)])
    (bcert := [(1126, false, 105), (1134, false, 105), (1142, false, 105), (1158, false, 105), (1190, false, 105), (1222, false, 105), (1254, false, 105), (1262, false, 105), (1270, false, 105), (1380, false, 105), (1381, false, 105), (1382, false, 105), (1384, false, 105), (1388, false, 105), (1390, false, 105), (1396, false, 105), (1398, false, 105), (1412, false, 105), (1414, false, 105), (1416, false, 105), (1444, false, 105), (1446, false, 105), (1448, false, 105), (1476, false, 105), (1478, false, 105), (1480, false, 105), (1508, false, 105), (1510, false, 105), (1516, false, 105), (1518, false, 105), (1524, false, 105), (1526, false, 105), (1636, false, 105), (1637, false, 105), (1638, false, 105), (1640, false, 105), (1644, false, 105), (1646, false, 105), (1652, false, 105), (1654, false, 105), (1668, false, 105), (1670, false, 105), (1672, false, 105), (1700, false, 105), (1702, false, 105), (1704, false, 105), (1732, false, 105), (1734, false, 105), (1736, false, 105), (1764, false, 105), (1766, false, 105), (1772, false, 105), (1774, false, 105), (1780, false, 105), (1782, false, 105), (1892, false, 105), (1893, false, 105), (1894, false, 105), (1896, false, 105), (1900, false, 105), (1902, false, 105), (1908, false, 105), (1910, false, 105), (1924, false, 105), (1926, false, 105), (1928, false, 105), (1956, false, 105), (1958, false, 105), (1960, false, 105), (1988, false, 105), (1990, false, 105), (1992, false, 105), (2020, false, 105), (2022, false, 105), (2028, false, 105), (2030, false, 105), (2036, false, 105), (2038, false, 105)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse3)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (9, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (21, true, 10), (26, true, 3), (50, true, 5), (51, true, 5), (54, true, 3), (56, true, 3), (58, true, 3), (59, true, 3), (61, true, 3), (62, true, 6), (63, true, 7), (68, true, 5), (88, true, 10), (90, true, 10), (91, true, 5), (92, true, 5), (93, true, 75), (96, true, 3), (99, true, 3), (101, true, 3), (103, true, 3), (105, true, 3), (107, true, 13), (110, true, 5), (128, true, 3), (131, true, 5), (134, true, 5), (135, true, 5), (137, true, 5), (138, true, 5), (141, true, 10), (142, true, 5), (143, true, 3), (145, true, 3), (147, true, 3), (150, true, 13), (152, true, 1), (153, true, 2), (154, true, 3), (155, true, 1), (157, true, 2), (160, true, 10), (161, true, 3), (164, true, 3), (168, true, 13), (170, true, 10), (171, true, 1), (173, true, 2), (177, true, 13), (181, true, 5), (182, true, 10), (183, true, 5), (195, true, 3), (196, true, 2), (198, true, 10), (199, true, 10), (200, true, 10), (202, true, 7), (203, true, 10), (257, true, 10), (258, true, 10), (259, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse3)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (5, true, 14), (6, true, 84), (9, true, 48), (10, true, 48), (12, true, 36), (14, true, 84), (15, true, 84), (16, true, 36), (19, true, 84), (50, true, 48), (51, true, 36), (52, true, 12), (62, true, 70), (68, true, 48), (88, true, 84), (90, true, 84), (91, true, 48), (92, true, 48), (94, true, 84), (108, true, 70), (110, true, 12), (111, true, 36), (130, true, 12), (131, true, 36), (134, true, 48), (135, true, 24), (137, true, 60), (138, true, 48), (140, true, 24), (141, true, 72), (142, true, 36), (148, true, 70), (158, true, 14), (160, true, 56), (167, true, 70), (170, true, 70), (174, true, 14), (176, true, 14), (178, true, 28), (179, true, 14), (180, true, 48), (182, true, 84), (183, true, 36), (185, true, 12), (187, true, 12), (188, true, 12), (194, true, 6), (196, true, 29), (197, true, 7), (198, true, 84), (199, true, 84), (200, true, 70), (203, true, 84), (257, true, 84), (258, true, 84), (259, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse3_subset r hr

