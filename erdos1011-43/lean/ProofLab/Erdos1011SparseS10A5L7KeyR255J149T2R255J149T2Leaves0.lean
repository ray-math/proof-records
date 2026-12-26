import ProofLab.Erdos1011SparseS10A5L7KeyR255J149T2R255J149T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (5, true, 20), (7, true, 20), (8, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (16, true, 70), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 30), (38, true, 40), (48, true, 340), (59, true, 90), (71, true, 23), (72, true, 23), (73, true, 44), (74, true, 45), (75, true, 45), (82, true, 90), (84, true, 45), (85, true, 45), (88, true, 3), (89, true, 3), (94, true, 22), (95, true, 22), (101, true, 63), (102, true, 23), (103, true, 4), (107, true, 3), (108, true, 3), (118, true, 90), (124, true, 90), (128, true, 20), (130, true, 20), (131, true, 30), (132, true, 20), (146, true, 45), (148, true, 20), (149, true, 20), (150, true, 20), (151, true, 20), (195, false, 40), (198, false, 340)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse0)
    (cert := [(0, true, 159), (1, true, 84), (2, true, 84), (3, true, 159), (8, true, 159), (10, true, 84), (11, true, 159), (13, true, 84), (14, true, 84), (15, true, 110), (16, true, 14), (17, true, 75), (18, true, 64), (19, true, 11), (21, true, 75), (22, true, 1), (23, true, 74), (24, true, 3), (25, true, 72), (26, true, 49), (27, true, 49), (28, true, 49), (29, true, 49), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 14), (35, true, 84), (39, true, 10), (40, true, 9), (41, true, 1), (42, true, 10), (43, true, 6), (44, true, 4), (49, true, 84), (50, true, 49), (51, true, 49), (52, true, 49), (53, true, 1993), (55, true, 75), (56, true, 75), (57, true, 75), (58, true, 75), (60, true, 84), (62, true, 14), (63, true, 75), (64, true, 75), (65, true, 75), (66, true, 75), (67, true, 75), (68, true, 75), (69, true, 75), (70, true, 75), (71, true, 110), (72, true, 37), (74, true, 110), (75, true, 37), (77, true, 1), (78, true, 73), (79, true, 24), (81, true, 28), (83, true, 70), (84, true, 110), (86, true, 37), (89, true, 26), (90, true, 72), (97, true, 98), (99, true, 49), (102, true, 147), (105, true, 98), (106, true, 75), (109, true, 98), (111, true, 49), (112, true, 75), (114, true, 75), (115, true, 75), (117, true, 28), (119, true, 70), (123, true, 14), (125, true, 84), (129, true, 14), (130, true, 84), (138, true, 75), (140, true, 75), (141, true, 75), (143, true, 75), (144, true, 75), (145, true, 49), (147, true, 75), (148, true, 159), (149, true, 159), (150, true, 159), (151, true, 84), (152, true, 10), (153, true, 65), (154, true, 65), (155, true, 65), (156, true, 65), (157, true, 65), (158, true, 65), (159, true, 65), (160, true, 65), (161, true, 65), (162, true, 65), (163, true, 65), (164, true, 65), (165, true, 65), (172, true, 65), (173, true, 65), (174, true, 65), (175, true, 65), (186, true, 65), (187, true, 65), (188, true, 65), (189, true, 65), (190, true, 65), (192, true, 65), (193, true, 65), (195, false, 10), (196, false, 10), (197, false, 10), (198, true, 84), (199, false, 10), (200, false, 2042)])
    (bcert := [(1380, false, 65), (1381, false, 65), (1382, false, 65), (1384, false, 65), (1385, false, 65), (1388, false, 65), (1389, false, 65), (1390, false, 65), (1396, false, 65), (1397, false, 65), (1398, false, 65), (1400, false, 65), (1401, false, 65), (1412, false, 65), (1413, false, 65), (1414, false, 65), (1416, false, 65), (1417, false, 65), (1420, false, 65), (1421, false, 65), (1422, false, 65), (1444, false, 65), (1446, false, 65), (1452, false, 65), (1454, false, 65), (1508, false, 65), (1509, false, 65), (1510, false, 65), (1512, false, 65), (1513, false, 65), (1516, false, 65), (1517, false, 65), (1518, false, 65), (1524, false, 65), (1525, false, 65), (1526, false, 65), (1528, false, 65), (1529, false, 65), (1540, false, 65), (1541, false, 65), (1542, false, 65), (1544, false, 65), (1545, false, 65), (1548, false, 65), (1549, false, 65), (1550, false, 65)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse0)
    (cert := [(0, true, 4158), (1, true, 2326), (2, true, 2326), (3, true, 4158), (4, true, 390), (6, true, 1832), (7, true, 988), (8, true, 4158), (9, true, 526), (10, true, 2784), (11, true, 4158), (12, true, 1518), (13, true, 3700), (14, true, 3242), (16, true, 958), (17, true, 458), (19, true, 458), (20, true, 108), (21, true, 350), (22, true, 458), (24, true, 458), (26, true, 774), (27, true, 774), (28, true, 774), (29, true, 774), (34, true, 958), (35, true, 3700), (38, true, 2048), (49, true, 3700), (50, true, 774), (51, true, 774), (52, true, 774), (54, true, 4158), (60, true, 3700), (61, true, 132), (62, true, 826), (71, true, 2926), (72, true, 2506), (74, true, 2926), (75, true, 2506), (76, true, 458), (77, true, 420), (78, true, 420), (79, true, 708), (80, true, 458), (81, true, 958), (83, true, 3700), (84, true, 2152), (86, true, 3280), (87, true, 458), (91, true, 1548), (92, true, 458), (93, true, 458), (96, true, 1378), (97, true, 170), (98, true, 458), (100, true, 774), (101, true, 5432), (104, true, 1548), (108, true, 1548), (110, true, 774), (113, true, 458), (116, true, 458), (117, true, 1784), (119, true, 2874), (120, true, 458), (121, true, 458), (122, true, 458), (125, true, 4658), (126, true, 36), (127, true, 422), (130, true, 3568), (131, true, 1090), (133, true, 458), (134, true, 458), (135, true, 458), (136, true, 458), (137, true, 458), (139, true, 458), (142, true, 458), (145, true, 774), (146, true, 1555), (147, true, 1832), (148, true, 4158), (149, true, 4158), (150, true, 4158), (151, true, 3700), (153, true, 916), (166, true, 458), (167, true, 458), (168, true, 458), (169, true, 458), (170, true, 458), (171, true, 458), (174, true, 458), (176, true, 458), (177, true, 458), (178, true, 458), (179, true, 458), (180, true, 458), (181, true, 458), (182, true, 458), (183, true, 458), (184, true, 458), (185, true, 458), (187, true, 458), (189, true, 458), (191, true, 458), (192, true, 458), (194, true, 458), (195, false, 2048), (198, true, 3700), (200, true, 3384)])
    (bcert := [(1380, false, 458), (1381, false, 458), (1382, false, 458), (1384, false, 458), (1385, false, 458), (1388, false, 458), (1390, false, 458), (1396, false, 458), (1397, false, 458), (1400, false, 458), (1401, false, 458), (1412, false, 458), (1414, false, 458), (1420, false, 458), (1422, false, 458), (1444, false, 458), (1446, false, 458), (1448, false, 458), (1452, false, 458), (1454, false, 458), (1460, false, 458), (1464, false, 458), (1508, false, 458), (1509, false, 458), (1512, false, 458), (1513, false, 458), (1524, false, 458), (1525, false, 458), (1528, false, 458), (1529, false, 458), (1572, false, 458), (1576, false, 458), (1588, false, 458), (1592, false, 458), (1636, false, 458), (1637, false, 458), (1638, false, 458), (1640, false, 458), (1641, false, 458), (1644, false, 458), (1646, false, 458), (1652, false, 458), (1653, false, 458), (1656, false, 458), (1657, false, 458), (1668, false, 458), (1670, false, 458), (1676, false, 458), (1678, false, 458), (1700, false, 458), (1702, false, 458), (1704, false, 458), (1708, false, 458), (1710, false, 458), (1716, false, 458), (1720, false, 458), (1764, false, 458), (1765, false, 458), (1768, false, 458), (1769, false, 458), (1780, false, 458), (1781, false, 458), (1784, false, 458), (1785, false, 458), (1828, false, 458), (1832, false, 458), (1844, false, 458), (1848, false, 458)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R255J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 255 149 2 ++ [⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R255J149t2_sparse0)
    (cert := [(38, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (195, false, 1), (199, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

