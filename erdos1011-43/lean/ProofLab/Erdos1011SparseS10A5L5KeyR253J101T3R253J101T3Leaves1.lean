import ProofLab.Erdos1011SparseS10A5L5KeyR253J101T3R253J101T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse1)
    (cert := [(0, true, 2430), (3, true, 2070), (4, true, 2550), (5, true, 960), (6, true, 2430), (7, true, 360), (8, true, 2310), (9, true, 1230), (10, true, 2190), (11, true, 2190), (12, true, 1320), (13, true, 120), (14, true, 120), (15, true, 120), (16, true, 120), (17, true, 120), (18, true, 706), (19, true, 120), (20, true, 120), (21, true, 240), (22, true, 120), (23, true, 120), (24, true, 120), (25, true, 240), (26, true, 120), (27, true, 240), (28, true, 120), (29, true, 120), (30, true, 120), (31, true, 240), (32, true, 120), (33, true, 240), (34, true, 120), (35, true, 120), (36, true, 30), (37, true, 90), (38, true, 60), (39, true, 180), (40, true, 120), (41, true, 240), (42, true, 1155), (44, true, 1155), (45, true, 706), (46, true, 120), (47, true, 706), (48, true, 120), (49, true, 706), (50, true, 706), (51, true, 706), (52, true, 2190), (54, true, 72), (55, true, 754), (56, true, 120), (57, true, 1155), (58, true, 120), (59, true, 120), (60, true, 120), (61, true, 120), (62, true, 120), (63, true, 120), (64, true, 120), (65, true, 120), (66, true, 120), (67, true, 120), (68, true, 120), (69, true, 120), (88, true, 19540), (89, true, 2190), (90, true, 1155), (92, true, 1155), (93, true, 706), (94, true, 120), (95, true, 706), (96, true, 120), (97, true, 706), (98, true, 706), (99, true, 706), (100, true, 3016), (102, true, 120), (103, true, 1155), (104, true, 120), (105, true, 120), (106, true, 120), (107, true, 120), (108, true, 120), (109, true, 120), (110, true, 120), (111, true, 30), (112, true, 90), (113, true, 120), (114, true, 120), (115, true, 120), (116, true, 120), (117, true, 120), (118, true, 120), (119, true, 120), (120, true, 120), (121, true, 706), (123, true, 315), (124, true, 840), (125, true, 480), (126, true, 1275), (128, true, 1710), (129, true, 1155), (131, true, 2310), (133, true, 1155), (134, true, 706), (135, true, 706), (136, true, 706), (137, true, 3016), (139, true, 120), (140, true, 706), (141, true, 706), (142, true, 24), (143, true, 682), (144, true, 3016), (145, true, 120), (146, true, 706), (147, true, 3016), (148, true, 1484), (149, true, 1484), (150, true, 48), (151, true, 1484), (152, true, 24), (153, true, 1508), (154, true, 1155), (156, true, 915), (158, true, 1275), (159, true, 1275), (160, true, 120), (161, true, 120), (162, true, 120), (163, true, 120), (164, true, 120), (165, true, 120), (166, true, 706), (167, true, 449), (168, true, 2430), (169, true, 2430), (170, true, 1844), (171, true, 2550), (172, true, 2550), (173, true, 2190), (174, true, 120), (175, true, 120), (176, true, 120), (177, true, 120), (178, true, 120), (179, true, 120), (180, true, 120), (181, true, 120), (182, true, 120), (183, true, 120), (184, true, 120), (185, true, 120), (186, true, 120), (187, true, 120), (188, true, 120), (189, true, 120), (190, true, 120), (191, true, 120), (192, true, 120), (193, true, 120), (194, true, 120), (195, true, 120), (196, true, 120), (197, true, 120), (198, true, 120), (199, true, 120), (200, true, 120), (201, true, 120), (202, true, 120), (203, true, 120), (204, true, 120), (205, true, 120), (206, true, 120), (207, true, 120), (208, true, 120), (209, true, 120), (210, true, 120), (211, true, 120), (212, true, 120), (213, true, 120), (214, true, 120), (215, true, 120), (216, true, 120), (217, true, 120), (218, true, 120), (219, true, 120), (220, true, 120), (221, true, 120), (222, true, 120), (223, true, 120), (224, true, 120), (225, true, 120), (226, true, 120), (227, false, 19540), (228, false, 120), (229, false, 120), (234, false, 120), (235, false, 120), (236, true, 2190)])
    (bcert := [(1126, false, 120), (1134, false, 120), (1142, false, 120), (1158, false, 120), (1190, false, 120), (1222, false, 120), (1254, false, 120), (1262, false, 120), (1270, false, 120), (1380, false, 120), (1381, false, 120), (1382, false, 120), (1384, false, 120), (1388, false, 120), (1390, false, 120), (1396, false, 120), (1398, false, 120), (1412, false, 120), (1414, false, 120), (1416, false, 120), (1444, false, 120), (1446, false, 120), (1448, false, 120), (1476, false, 120), (1478, false, 120), (1480, false, 120), (1508, false, 120), (1510, false, 120), (1516, false, 120), (1518, false, 120), (1524, false, 120), (1526, false, 120), (1636, false, 120), (1637, false, 120), (1638, false, 120), (1640, false, 120), (1644, false, 120), (1646, false, 120), (1652, false, 120), (1654, false, 120), (1668, false, 120), (1670, false, 120), (1672, false, 120), (1700, false, 120), (1702, false, 120), (1704, false, 120), (1732, false, 120), (1734, false, 120), (1736, false, 120), (1764, false, 120), (1766, false, 120), (1772, false, 120), (1774, false, 120), (1780, false, 120), (1782, false, 120), (1892, false, 120), (1893, false, 120), (1894, false, 120), (1896, false, 120), (1900, false, 120), (1902, false, 120), (1908, false, 120), (1910, false, 120), (1924, false, 120), (1926, false, 120), (1928, false, 120), (1956, false, 120), (1958, false, 120), (1960, false, 120), (1988, false, 120), (1990, false, 120), (1992, false, 120), (2020, false, 120), (2022, false, 120), (2028, false, 120), (2030, false, 120), (2036, false, 120), (2038, false, 120)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (42, true, 1), (43, true, 1), (53, true, 2), (57, true, 1), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (88, true, 2), (90, true, 1), (91, true, 1), (101, true, 2), (103, true, 1), (122, true, 1), (127, true, 1), (128, true, 2), (130, true, 1), (132, true, 2), (133, true, 1), (138, true, 2), (144, true, 2), (147, true, 2), (148, true, 2), (152, true, 2), (155, true, 1), (156, true, 1), (157, true, 2), (167, true, 1), (168, true, 2), (170, true, 2), (171, true, 2), (172, true, 2), (173, true, 2), (227, false, 2), (235, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse1)
    (cert := [(70, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (172, true, 1), (230, false, 1), (234, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R253J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 253 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R253J101t3_sparse1)
    (cert := [(70, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (172, true, 1), (230, false, 1), (233, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R253J101t3_sparse1_subset r hr

