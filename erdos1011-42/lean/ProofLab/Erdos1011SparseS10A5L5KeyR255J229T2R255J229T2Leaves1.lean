import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse1)
    (cert := [(2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (26, true, 3), (31, true, 5), (32, true, 5), (33, true, 5), (42, true, 3), (51, true, 3), (57, true, 10), (58, true, 10), (59, true, 10), (61, true, 3), (69, true, 3), (70, true, 3), (74, true, 10), (75, true, 5), (76, true, 5), (77, true, 5), (81, true, 3), (83, true, 3), (85, true, 3), (88, true, 3), (89, true, 2), (90, true, 1), (91, true, 6), (92, true, 6), (93, true, 3), (94, true, 5), (95, true, 5), (96, true, 5), (97, true, 10), (102, true, 6), (103, true, 6), (104, true, 3), (105, true, 1), (106, true, 11), (110, true, 1), (111, true, 1), (112, true, 1), (118, true, 3), (124, true, 3), (127, true, 3), (130, true, 2), (131, true, 1), (137, true, 3), (138, true, 3), (142, true, 3), (144, true, 3), (146, true, 3), (149, true, 3), (150, true, 2), (152, true, 10), (154, true, 10), (156, true, 10), (157, true, 10), (158, true, 7), (159, true, 10), (160, true, 10), (201, true, 10), (202, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse1)
    (cert := [(0, true, 22), (1, true, 18), (5, true, 4), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 26), (13, true, 4), (15, true, 4), (17, true, 4), (19, true, 4), (22, true, 4), (24, true, 4), (27, true, 9), (30, true, 4), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (43, true, 9), (44, true, 4), (45, true, 2), (46, true, 2), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (52, true, 9), (53, true, 4), (54, true, 4), (55, true, 4), (61, true, 9), (64, true, 4), (65, true, 2), (66, true, 2), (67, true, 4), (68, true, 9), (71, true, 9), (72, true, 4), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 18), (79, true, 150), (81, true, 9), (83, true, 9), (86, true, 9), (87, true, 9), (90, true, 9), (93, true, 66), (96, true, 66), (100, true, 44), (101, true, 154), (107, true, 44), (108, true, 4), (111, true, 9), (113, true, 4), (114, true, 4), (115, true, 4), (116, true, 9), (119, true, 4), (120, true, 2), (121, true, 2), (122, true, 4), (124, true, 9), (125, true, 9), (128, true, 4), (129, true, 9), (132, true, 4), (133, true, 4), (134, true, 4), (136, true, 9), (139, true, 9), (140, true, 4), (142, true, 9), (143, true, 9), (145, true, 4), (146, true, 9), (149, true, 9), (150, true, 13), (151, true, 22), (152, true, 22), (153, true, 22), (154, true, 22), (155, true, 22), (156, true, 22), (157, true, 22), (158, true, 22), (159, true, 13), (160, true, 18), (161, true, 4), (162, true, 4), (163, true, 4), (164, true, 4), (165, true, 4), (166, true, 4), (167, true, 4), (168, true, 4), (169, true, 4), (170, true, 4), (171, true, 4), (172, true, 4), (173, true, 4), (174, true, 4), (175, true, 4), (176, true, 4), (177, true, 4), (178, true, 4), (179, true, 4), (180, true, 4), (181, true, 4), (182, true, 4), (183, true, 4), (184, true, 4), (185, true, 4), (186, true, 4), (187, true, 4), (188, true, 4), (189, true, 4), (190, true, 4), (191, true, 4), (192, true, 4), (193, true, 4), (194, true, 4), (195, true, 4), (196, true, 4), (200, true, 168), (201, false, 220)])
    (bcert := [(1636, false, 4), (1637, false, 4), (1638, false, 4), (1640, false, 4), (1641, false, 4), (1644, false, 4), (1645, false, 4), (1646, false, 4), (1652, false, 4), (1654, false, 4), (1668, false, 4), (1669, false, 4), (1670, false, 4), (1672, false, 4), (1673, false, 4), (1676, false, 4), (1677, false, 4), (1678, false, 4), (1700, false, 4), (1701, false, 4), (1702, false, 4), (1704, false, 4), (1705, false, 4), (1708, false, 4), (1709, false, 4), (1710, false, 4), (1732, false, 4), (1733, false, 4), (1734, false, 4), (1736, false, 4), (1737, false, 4), (1740, false, 4), (1741, false, 4), (1742, false, 4), (1764, false, 4), (1765, false, 4), (1766, false, 4), (1768, false, 4), (1769, false, 4), (1772, false, 4), (1773, false, 4), (1774, false, 4), (1796, false, 4), (1797, false, 4), (1798, false, 4), (1800, false, 4), (1801, false, 4), (1804, false, 4), (1805, false, 4), (1806, false, 4), (1828, false, 4), (1829, false, 4), (1830, false, 4), (1832, false, 4), (1833, false, 4), (1836, false, 4), (1837, false, 4), (1838, false, 4), (1860, false, 4), (1861, false, 4), (1862, false, 4), (1864, false, 4), (1868, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse1)
    (cert := [(0, true, 17), (1, true, 14), (5, true, 3), (7, true, 17), (8, true, 14), (9, true, 14), (10, true, 14), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 1), (21, true, 2), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 14), (28, true, 3), (29, true, 1), (30, true, 2), (31, true, 7), (32, true, 7), (33, true, 7), (41, true, 14), (52, true, 14), (69, true, 14), (70, true, 14), (73, true, 126), (75, true, 7), (76, true, 7), (77, true, 7), (78, true, 3), (80, true, 14), (82, true, 14), (84, true, 14), (87, true, 14), (89, true, 14), (91, true, 13), (93, true, 8), (94, true, 9), (95, true, 10), (96, true, 2), (98, true, 13), (99, true, 1), (102, true, 10), (103, true, 10), (104, true, 10), (106, true, 14), (109, true, 14), (117, true, 14), (123, true, 14), (126, true, 14), (129, true, 14), (135, true, 14), (138, true, 14), (141, true, 14), (144, true, 14), (147, true, 14), (148, true, 7), (151, true, 20), (152, true, 20), (153, true, 20), (154, true, 3), (155, true, 17), (156, true, 17), (157, true, 20), (158, true, 20), (159, true, 20), (160, true, 14), (161, true, 3), (197, true, 3), (198, true, 3), (200, true, 3), (201, true, 9), (202, false, 126), (205, false, 14)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1414, false, 3), (1444, false, 3), (1445, false, 3), (1446, false, 3), (1476, false, 3), (1477, false, 3), (1478, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1540, false, 3), (1541, false, 3), (1542, false, 3), (1572, false, 3), (1573, false, 3), (1574, false, 3), (1604, false, 3), (1605, false, 3), (1606, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1644, false, 3), (1646, false, 3), (1652, false, 3), (1654, false, 3), (1656, false, 3), (1668, false, 3), (1669, false, 3), (1670, false, 3), (1700, false, 3), (1701, false, 3), (1702, false, 3), (1732, false, 3), (1733, false, 3), (1734, false, 3), (1764, false, 3), (1765, false, 3), (1766, false, 3), (1796, false, 3), (1797, false, 3), (1798, false, 3), (1828, false, 3), (1829, false, 3), (1830, false, 3), (1860, false, 3), (1861, false, 3), (1862, false, 3), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1900, false, 3), (1902, false, 3), (1908, false, 3), (1910, false, 3), (1912, false, 3), (1924, false, 3), (1925, false, 3), (1926, false, 3), (1956, false, 3), (1957, false, 3), (1958, false, 3), (1988, false, 3), (1989, false, 3), (1990, false, 3), (2020, false, 3), (2021, false, 3), (2022, false, 3), (2052, false, 3), (2053, false, 3), (2054, false, 3), (2084, false, 3), (2085, false, 3), (2086, false, 3), (2116, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse1)
    (cert := [(56, true, 1), (60, true, 1), (62, true, 1), (63, true, 1), (152, true, 1), (153, true, 1), (159, true, 1), (203, false, 1), (205, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse1_subset r hr

