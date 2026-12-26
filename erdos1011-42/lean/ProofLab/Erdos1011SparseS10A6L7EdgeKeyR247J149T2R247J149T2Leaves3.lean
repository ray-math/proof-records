import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T2R247J149T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse3)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (36, true, 1), (38, true, 1), (41, true, 1), (47, true, 2), (58, true, 2), (61, true, 1), (62, true, 8), (64, true, 2), (65, true, 2), (68, true, 1), (71, true, 1), (77, true, 2), (85, true, 1), (89, true, 1), (91, true, 2), (95, true, 2), (97, true, 1), (98, true, 1), (100, true, 2), (104, true, 1), (105, true, 1), (106, true, 2), (108, true, 2), (112, true, 2), (116, true, 2), (119, true, 2), (123, true, 2), (124, true, 2), (132, true, 1), (135, true, 2), (138, true, 2), (139, true, 2), (187, true, 4), (188, true, 2), (189, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse3)
    (cert := [(0, true, 288), (1, true, 109), (3, true, 222), (7, true, 116), (10, true, 237), (11, true, 66), (12, true, 69), (13, true, 3), (14, true, 249), (15, true, 6), (17, true, 291), (18, true, 285), (19, true, 240), (20, true, 240), (21, true, 240), (22, true, 291), (23, true, 3), (24, true, 6), (25, true, 3), (26, true, 42), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 48), (31, true, 48), (32, true, 18), (33, true, 30), (34, true, 48), (35, true, 3), (36, true, 120), (38, true, 120), (40, true, 3), (41, true, 120), (43, true, 3), (44, true, 6), (45, true, 3), (47, true, 80), (48, true, 3), (49, true, 6), (50, true, 3), (51, true, 3), (52, true, 48), (53, true, 48), (54, true, 3), (58, true, 160), (60, true, 3), (61, true, 120), (63, true, 240), (64, true, 240), (65, true, 240), (66, true, 288), (67, true, 120), (69, true, 3), (71, true, 120), (72, true, 3), (73, true, 6), (74, true, 3), (75, true, 80), (78, true, 3), (79, true, 6), (80, true, 3), (81, true, 3), (82, true, 48), (83, true, 48), (84, true, 3), (85, true, 120), (87, true, 3), (88, true, 48), (89, true, 168), (91, true, 144), (93, true, 80), (96, true, 120), (98, true, 168), (99, true, 24), (100, true, 168), (102, true, 3), (104, true, 120), (105, true, 114), (106, true, 243), (107, true, 3), (108, true, 80), (111, true, 3), (112, true, 86), (114, true, 3), (115, true, 80), (117, true, 80), (120, true, 160), (123, true, 160), (125, true, 3), (126, true, 6), (127, true, 3), (128, true, 3), (129, true, 48), (130, true, 48), (131, true, 3), (133, true, 80), (134, true, 40), (135, true, 246), (136, true, 288), (137, true, 291), (138, true, 249), (139, true, 240), (140, true, 45), (141, true, 3), (142, true, 3), (143, true, 48), (144, true, 48), (145, true, 3), (146, true, 3), (147, true, 3), (148, true, 6), (149, true, 3), (150, true, 3), (151, true, 6), (152, true, 3), (153, true, 3), (154, true, 48), (155, true, 48), (156, true, 3), (157, true, 3), (158, true, 3), (159, true, 3), (160, true, 6), (161, true, 3), (162, true, 3), (163, true, 6), (164, true, 3), (165, true, 3), (166, true, 48), (167, true, 48), (168, true, 3), (169, true, 3), (170, true, 3), (171, true, 3), (172, true, 6), (173, true, 3), (174, true, 3), (175, true, 6), (176, true, 3), (177, true, 3), (178, true, 48), (179, true, 48), (180, true, 3), (181, true, 45), (182, true, 3), (183, true, 3), (184, true, 42), (185, true, 3), (187, true, 768), (188, true, 160), (189, true, 240)])
    (bcert := [(1380, false, 45), (1381, false, 45), (1382, false, 45), (1384, false, 45), (1385, false, 42), (1396, false, 45), (1398, false, 42), (1400, false, 3), (1412, false, 45), (1413, false, 42), (1414, false, 45), (1416, false, 42), (1417, false, 39), (1444, false, 45), (1446, false, 45), (1460, false, 42), (1462, false, 39), (1508, false, 45), (1509, false, 42), (1510, false, 42), (1512, false, 45), (1513, false, 42), (1524, false, 3), (1528, false, 3), (1540, false, 42), (1541, false, 39), (1542, false, 42), (1544, false, 42), (1545, false, 39), (1636, false, 45), (1637, false, 45), (1638, false, 45), (1640, false, 45), (1641, false, 42), (1652, false, 45), (1654, false, 42), (1656, false, 3), (1668, false, 45), (1669, false, 42), (1670, false, 45), (1672, false, 42), (1673, false, 39), (1700, false, 45), (1702, false, 45), (1716, false, 42), (1718, false, 39), (1764, false, 45), (1765, false, 42), (1766, false, 42), (1768, false, 45), (1769, false, 42), (1780, false, 3), (1784, false, 3), (1796, false, 42), (1797, false, 39), (1798, false, 42), (1800, false, 42), (1801, false, 39), (1892, false, 45), (1893, false, 45), (1894, false, 45), (1896, false, 45), (1897, false, 42), (1908, false, 45), (1910, false, 42), (1912, false, 3), (1924, false, 45), (1925, false, 42), (1926, false, 45), (1928, false, 42), (1929, false, 39), (1956, false, 45), (1958, false, 45), (1972, false, 42), (1974, false, 39), (2020, false, 45), (2021, false, 42), (2022, false, 42), (2024, false, 45), (2025, false, 42), (2036, false, 3), (2040, false, 3), (2052, false, 42), (2053, false, 39), (2054, false, 42), (2056, false, 42), (2057, false, 39)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse3)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (37, true, 1), (38, true, 1), (42, true, 1), (46, true, 2), (55, true, 2), (56, true, 2), (57, true, 8), (61, true, 1), (67, true, 1), (70, true, 1), (75, true, 2), (86, true, 1), (88, true, 2), (91, true, 1), (92, true, 2), (97, true, 1), (100, true, 2), (101, true, 1), (103, true, 1), (105, true, 1), (107, true, 2), (109, true, 2), (112, true, 2), (116, true, 2), (118, true, 2), (121, true, 4), (132, true, 1), (138, true, 2), (186, true, 4), (187, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse3)
    (cert := [(0, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (36, true, 1), (39, true, 1), (42, true, 1), (46, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 10), (61, true, 1), (68, true, 1), (71, true, 1), (76, true, 2), (85, true, 1), (89, true, 1), (90, true, 2), (94, true, 2), (96, true, 1), (99, true, 2), (101, true, 1), (103, true, 1), (105, true, 2), (107, true, 1), (110, true, 2), (113, true, 2), (116, true, 2), (118, true, 2), (122, true, 4), (132, true, 1), (137, true, 2), (138, true, 2), (186, true, 4), (187, true, 2), (188, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

