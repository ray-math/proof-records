import ProofLab.Erdos1011SparseS9A6L5EdgeB1R127J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse1)
    (cert := [(0, true, 973), (1, true, 462), (3, true, 602), (6, true, 364), (8, true, 980), (10, true, 882), (12, true, 1673), (13, true, 1491), (14, true, 889), (15, true, 1491), (16, true, 889), (17, true, 1155), (20, true, 91), (21, true, 266), (22, true, 84), (24, true, 91), (25, true, 182), (26, true, 84), (27, true, 84), (28, true, 84), (30, true, 175), (32, true, 266), (33, true, 301), (34, true, 301), (36, true, 301), (40, true, 241), (41, true, 602), (53, true, 889), (54, true, 301), (55, true, 301), (57, true, 301), (58, true, 1400), (59, true, 672), (64, true, 241), (66, true, 763), (67, true, 336), (69, true, 1099), (76, true, 427), (77, true, 175), (78, true, 588), (79, true, 511), (80, true, 525), (81, true, 77), (85, true, 241), (87, true, 84), (88, true, 77), (89, true, 98), (90, true, 84), (94, true, 241), (95, true, 84), (97, true, 91), (98, true, 241), (101, true, 166), (102, true, 75), (103, true, 648), (105, true, 391), (107, true, 84), (108, true, 84), (110, true, 84), (111, true, 84), (112, true, 175), (114, true, 84), (116, true, 45), (117, true, 256), (118, true, 98), (119, true, 1155), (120, true, 1071), (121, true, 973), (122, true, 1057), (123, true, 798), (125, true, 441), (134, true, 84), (135, true, 175), (136, true, 84), (137, true, 84), (138, true, 91), (139, true, 84), (140, true, 84), (141, true, 84), (142, true, 84), (143, true, 175), (144, true, 84), (145, true, 175), (146, true, 175), (147, true, 84), (150, true, 91), (151, true, 91), (152, true, 7), (153, true, 84), (155, false, 602), (157, true, 2072), (158, true, 889)])
    (bcert := [(1252, false, 266), (1253, false, 266), (1254, false, 266), (1256, false, 266), (1257, false, 175), (1260, false, 266), (1261, false, 175), (1262, false, 266), (1268, false, 266), (1270, false, 175), (1272, false, 182), (1284, false, 266), (1285, false, 266), (1286, false, 266), (1288, false, 175), (1289, false, 175), (1292, false, 175), (1293, false, 175), (1294, false, 175), (1300, false, 91), (1304, false, 91), (1316, false, 266), (1317, false, 182), (1318, false, 266), (1320, false, 259), (1321, false, 175), (1324, false, 175), (1325, false, 91), (1326, false, 175), (1332, false, 175), (1334, false, 84), (1336, false, 175), (1348, false, 182), (1349, false, 182), (1350, false, 182), (1352, false, 175), (1353, false, 175), (1356, false, 91), (1357, false, 91), (1358, false, 91), (1364, false, 91), (1368, false, 91), (1380, false, 266), (1381, false, 266), (1382, false, 266), (1384, false, 266), (1385, false, 175), (1388, false, 266), (1389, false, 175), (1390, false, 266), (1396, false, 266), (1398, false, 175), (1400, false, 182), (1412, false, 266), (1413, false, 266), (1414, false, 266), (1416, false, 175), (1417, false, 175), (1420, false, 175), (1421, false, 175), (1422, false, 175), (1428, false, 91), (1432, false, 91), (1444, false, 266), (1445, false, 182), (1446, false, 266), (1448, false, 259), (1449, false, 175), (1452, false, 175), (1453, false, 91), (1454, false, 175), (1460, false, 175), (1462, false, 84), (1464, false, 175), (1476, false, 182), (1477, false, 182), (1478, false, 182), (1480, false, 175), (1481, false, 175), (1484, false, 91), (1485, false, 91), (1486, false, 91), (1492, false, 91), (1496, false, 91), (1508, false, 91), (1509, false, 91), (1510, false, 91), (1512, false, 91), (1516, false, 91), (1518, false, 91), (1524, false, 91), (1528, false, 7), (1540, false, 91), (1541, false, 91), (1542, false, 91), (1572, false, 91), (1573, false, 7), (1574, false, 91), (1576, false, 84), (1604, false, 7), (1605, false, 7), (1606, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse1)
    (cert := [(0, true, 14), (3, true, 2), (4, true, 12), (5, true, 12), (8, true, 114), (11, true, 6), (12, true, 116), (13, true, 116), (14, true, 14), (15, true, 116), (16, true, 14), (19, true, 2), (23, true, 2), (29, true, 2), (33, true, 6), (34, true, 6), (35, true, 2), (36, true, 6), (37, true, 2), (38, true, 2), (40, true, 18), (43, true, 2), (44, true, 116), (45, true, 116), (46, true, 94), (47, true, 102), (54, true, 6), (55, true, 6), (56, true, 2), (57, true, 6), (61, true, 2), (62, true, 2), (63, true, 6), (64, true, 12), (65, true, 2), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 2), (73, true, 2), (74, true, 14), (78, true, 16), (79, true, 8), (80, true, 12), (84, true, 18), (86, true, 2), (93, true, 18), (96, true, 2), (98, true, 12), (99, true, 6), (101, true, 18), (105, true, 36), (108, true, 4), (109, true, 4), (113, true, 6), (115, true, 6), (118, true, 3), (119, true, 12), (120, true, 12), (121, true, 102), (122, true, 102), (123, true, 12), (124, true, 2), (156, true, 326), (157, false, 102)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse1)
    (cert := [(0, true, 3465), (3, true, 4011), (8, true, 2730), (12, true, 4011), (13, true, 2464), (14, true, 2464), (15, true, 2464), (16, true, 2464), (17, true, 4011), (18, true, 763), (19, true, 63), (21, true, 1001), (23, true, 826), (25, true, 1001), (29, true, 826), (31, true, 728), (32, true, 273), (33, true, 1092), (34, true, 1092), (36, true, 1092), (37, true, 280), (38, true, 280), (39, true, 624), (43, true, 280), (48, true, 2184), (49, true, 3010), (50, true, 3010), (51, true, 378), (54, true, 1092), (55, true, 1092), (57, true, 1092), (60, true, 280), (62, true, 280), (64, true, 624), (65, true, 280), (66, true, 1092), (67, true, 2184), (69, true, 1092), (70, true, 2184), (72, true, 189), (75, true, 1092), (77, true, 1092), (78, true, 1449), (79, true, 1827), (80, true, 2184), (82, true, 624), (86, true, 735), (88, true, 455), (91, true, 312), (92, true, 312), (96, true, 735), (97, true, 455), (98, true, 624), (102, true, 624), (104, true, 1872), (106, true, 936), (108, true, 672), (109, true, 63), (112, true, 455), (116, true, 624), (117, true, 468), (119, true, 3185), (120, true, 3185), (121, true, 3731), (122, true, 3731), (123, true, 2184), (125, true, 1456), (126, true, 280), (127, true, 280), (128, true, 280), (129, true, 280), (130, true, 280), (131, true, 280), (132, true, 189), (133, true, 735), (135, true, 455), (137, true, 735), (138, true, 455), (140, true, 735), (143, true, 455), (145, true, 455), (146, true, 455), (147, true, 546), (148, true, 455), (149, true, 280), (154, true, 546), (157, true, 8582)])
    (bcert := [(1252, false, 1001), (1253, false, 1001), (1254, false, 1001), (1256, false, 1001), (1257, false, 455), (1260, false, 1001), (1261, false, 266), (1262, false, 1001), (1268, false, 1001), (1270, false, 1001), (1272, false, 455), (1284, false, 1001), (1285, false, 455), (1286, false, 546), (1288, false, 1001), (1289, false, 455), (1292, false, 546), (1294, false, 546), (1300, false, 455), (1304, false, 455), (1316, false, 1001), (1317, false, 455), (1318, false, 546), (1320, false, 1001), (1321, false, 455), (1324, false, 546), (1326, false, 546), (1332, false, 455), (1336, false, 455), (1348, false, 1001), (1349, false, 455), (1350, false, 546), (1352, false, 1001), (1353, false, 455), (1356, false, 546), (1358, false, 546), (1364, false, 455), (1368, false, 455), (1380, false, 1001), (1381, false, 1001), (1382, false, 1001), (1384, false, 1001), (1385, false, 455), (1388, false, 1001), (1389, false, 266), (1390, false, 1001), (1396, false, 1001), (1398, false, 1001), (1400, false, 455), (1412, false, 1001), (1413, false, 455), (1414, false, 546), (1416, false, 1001), (1417, false, 455), (1420, false, 546), (1422, false, 546), (1428, false, 455), (1432, false, 455), (1444, false, 1001), (1445, false, 455), (1446, false, 546), (1448, false, 1001), (1449, false, 455), (1452, false, 546), (1454, false, 546), (1460, false, 455), (1464, false, 455), (1476, false, 1001), (1477, false, 455), (1478, false, 546), (1480, false, 1001), (1481, false, 455), (1484, false, 546), (1486, false, 546), (1492, false, 455), (1496, false, 455), (1508, false, 546), (1509, false, 546), (1510, false, 546), (1512, false, 546), (1516, false, 546), (1518, false, 546), (1524, false, 546), (1526, false, 546), (1540, false, 546), (1542, false, 91), (1544, false, 546), (1548, false, 91), (1550, false, 91), (1572, false, 546), (1574, false, 91), (1576, false, 546), (1580, false, 91), (1582, false, 91), (1604, false, 546), (1606, false, 91), (1608, false, 546), (1612, false, 91), (1614, false, 91)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse1)
    (cert := [(2, true, 1), (3, true, 1), (4, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (39, true, 1), (40, true, 1), (42, true, 1), (52, true, 11), (63, true, 2), (66, true, 1), (67, true, 1), (69, true, 1), (70, true, 1), (78, true, 1), (79, true, 1), (83, true, 2), (92, true, 2), (99, true, 2), (100, true, 1), (102, true, 1), (104, true, 4), (118, true, 1), (119, true, 1), (120, true, 1), (123, true, 1), (155, true, 1), (156, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

