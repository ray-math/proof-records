import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T2R247J149T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse2)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (25, true, 1), (27, true, 1), (29, true, 1), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 22), (39, true, 1), (44, true, 1), (46, true, 2), (52, true, 1), (55, true, 4), (57, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 2), (66, true, 4), (69, true, 1), (73, true, 2), (74, true, 1), (75, true, 2), (78, true, 1), (82, true, 1), (83, true, 2), (84, true, 2), (89, true, 4), (91, true, 2), (92, true, 2), (94, true, 2), (97, true, 2), (98, true, 4), (104, true, 8), (115, true, 1), (117, true, 1), (118, true, 2), (120, true, 2), (121, true, 2), (143, true, 2), (144, true, 2), (146, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse2)
    (cert := [(0, true, 2), (2, true, 6), (3, true, 4), (4, true, 6), (8, true, 6), (9, true, 6), (10, true, 34), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 4), (15, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (25, true, 6), (28, true, 6), (29, true, 6), (32, true, 2), (35, true, 6), (37, true, 62), (39, true, 6), (41, true, 28), (45, true, 6), (48, true, 16), (49, true, 28), (53, true, 6), (56, true, 2), (57, true, 6), (62, true, 6), (63, true, 6), (67, true, 2), (70, true, 6), (75, true, 12), (77, true, 6), (78, true, 6), (83, true, 12), (85, true, 6), (86, true, 2), (91, true, 2), (94, true, 2), (99, true, 2), (101, true, 2), (103, true, 4), (105, true, 2), (113, true, 2), (114, true, 1), (118, true, 6), (120, true, 6), (141, false, 28), (143, true, 16), (144, true, 6), (145, false, 28), (146, true, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse2)
    (cert := [(0, true, 168), (1, true, 78), (5, true, 168), (6, true, 27), (8, true, 42), (9, true, 147), (10, true, 85), (11, true, 147), (13, true, 133), (15, true, 112), (17, true, 112), (18, true, 112), (19, true, 168), (20, true, 14), (21, true, 21), (22, true, 21), (23, true, 35), (24, true, 35), (26, true, 56), (28, true, 56), (30, true, 56), (32, true, 48), (35, true, 112), (40, true, 56), (45, true, 56), (46, true, 133), (47, true, 154), (48, true, 147), (50, true, 27), (51, true, 112), (52, true, 56), (56, true, 48), (57, true, 56), (58, true, 14), (60, true, 42), (62, true, 28), (63, true, 98), (65, true, 16), (68, true, 32), (70, true, 56), (72, true, 70), (74, true, 77), (75, true, 21), (76, true, 35), (78, true, 56), (79, true, 77), (80, true, 56), (82, true, 35), (88, true, 48), (90, true, 14), (91, true, 62), (93, true, 14), (96, true, 48), (99, true, 16), (100, true, 32), (101, true, 112), (105, true, 48), (106, true, 35), (107, true, 1), (108, true, 34), (109, true, 21), (110, true, 14), (111, true, 35), (112, true, 35), (115, true, 24), (116, true, 32), (118, true, 147), (119, true, 168), (120, true, 168), (121, true, 147), (122, true, 112), (123, true, 105), (124, true, 14), (125, true, 35), (126, true, 14), (127, true, 14), (128, true, 14), (129, true, 35), (130, true, 35), (131, true, 35), (132, true, 35), (133, true, 35), (134, true, 35), (135, true, 35), (136, true, 35), (137, true, 14), (138, true, 21), (139, true, 21), (143, true, 434), (144, true, 112), (145, true, 139)])
    (bcert := [(1132, false, 70), (1133, false, 70), (1134, false, 70), (1164, false, 70), (1165, false, 49), (1166, false, 70), (1196, false, 70), (1198, false, 70), (1260, false, 70), (1261, false, 70), (1262, false, 70), (1292, false, 49), (1293, false, 49), (1294, false, 49), (1324, false, 35), (1326, false, 35), (1380, false, 70), (1381, false, 70), (1382, false, 70), (1384, false, 70), (1385, false, 70), (1388, false, 35), (1389, false, 21), (1390, false, 35), (1396, false, 70), (1397, false, 49), (1398, false, 56), (1400, false, 49), (1401, false, 49), (1412, false, 70), (1413, false, 35), (1414, false, 70), (1416, false, 35), (1417, false, 35), (1420, false, 35), (1422, false, 35), (1444, false, 70), (1446, false, 70), (1448, false, 49), (1452, false, 35), (1454, false, 35), (1460, false, 70), (1462, false, 56), (1464, false, 49), (1508, false, 70), (1509, false, 70), (1510, false, 56), (1512, false, 70), (1513, false, 70), (1516, false, 21), (1517, false, 21), (1518, false, 21), (1524, false, 49), (1525, false, 49), (1526, false, 35), (1528, false, 49), (1529, false, 49), (1540, false, 35), (1541, false, 35), (1542, false, 35), (1544, false, 35), (1545, false, 35), (1572, false, 49), (1574, false, 35), (1576, false, 49), (1588, false, 49), (1590, false, 35), (1592, false, 49), (1636, false, 70), (1637, false, 70), (1638, false, 70), (1640, false, 70), (1641, false, 70), (1644, false, 35), (1645, false, 21), (1646, false, 35), (1652, false, 70), (1653, false, 49), (1654, false, 56), (1656, false, 49), (1657, false, 49), (1668, false, 70), (1669, false, 35), (1670, false, 70), (1672, false, 35), (1673, false, 35), (1676, false, 35), (1678, false, 35), (1700, false, 70), (1702, false, 70), (1704, false, 49), (1708, false, 35), (1710, false, 35), (1716, false, 70), (1718, false, 56), (1720, false, 49), (1764, false, 70), (1765, false, 70), (1766, false, 56), (1768, false, 70), (1769, false, 70), (1772, false, 21), (1773, false, 21), (1774, false, 21), (1780, false, 49), (1781, false, 49), (1782, false, 35), (1784, false, 49), (1785, false, 49), (1796, false, 35), (1797, false, 35), (1798, false, 35), (1800, false, 35), (1801, false, 35), (1828, false, 49), (1830, false, 35), (1832, false, 49), (1844, false, 49), (1846, false, 35), (1848, false, 49), (1892, false, 35), (1893, false, 35), (1894, false, 35), (1896, false, 35), (1897, false, 35), (1908, false, 35), (1909, false, 14), (1910, false, 21), (1912, false, 14), (1913, false, 14), (1924, false, 35), (1926, false, 35), (1956, false, 35), (1958, false, 35), (1960, false, 14), (1972, false, 35), (1974, false, 21), (1976, false, 14), (2020, false, 35), (2021, false, 35), (2022, false, 21), (2024, false, 35), (2025, false, 35), (2036, false, 14), (2037, false, 14), (2040, false, 14), (2041, false, 14), (2084, false, 14), (2088, false, 14), (2100, false, 14), (2104, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 2 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t2_sparse2)
    (cert := [(0, true, 3), (2, true, 3), (4, true, 3), (5, true, 2), (7, true, 3), (8, true, 3), (9, true, 3), (11, true, 2), (13, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 2), (26, true, 1), (27, true, 1), (30, true, 1), (31, true, 3), (32, true, 3), (34, true, 33), (38, true, 1), (42, true, 3), (43, true, 3), (45, true, 1), (53, true, 1), (54, true, 6), (57, true, 1), (60, true, 1), (61, true, 3), (62, true, 3), (64, true, 6), (71, true, 1), (73, true, 2), (74, true, 3), (75, true, 2), (78, true, 1), (79, true, 3), (81, true, 1), (82, true, 1), (83, true, 2), (87, true, 6), (91, true, 3), (92, true, 3), (95, true, 6), (99, true, 3), (100, true, 3), (102, true, 12), (115, true, 1), (117, true, 2), (118, true, 3), (120, true, 3), (121, true, 3), (141, true, 6), (142, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

