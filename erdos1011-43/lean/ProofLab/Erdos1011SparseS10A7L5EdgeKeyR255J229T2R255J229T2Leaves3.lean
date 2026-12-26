import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR255J229T2R255J229T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse3)
    (cert := [(0, true, 2), (1, true, 1), (3, true, 2), (6, true, 1), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 9), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 2), (44, true, 1), (47, true, 13), (49, true, 1), (50, true, 1), (56, true, 1), (57, true, 1), (58, true, 12), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (72, true, 2), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 2), (77, true, 2), (79, true, 2), (81, true, 2), (83, true, 2), (85, true, 1), (86, true, 1), (87, true, 4), (90, true, 1), (91, true, 1), (93, true, 1), (95, true, 2), (97, true, 2), (99, true, 2), (101, true, 2), (109, true, 13), (110, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a7l5edge_R255J229t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse3)
    (cert := [(0, true, 13), (1, true, 10), (6, true, 3), (10, true, 13), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 16), (15, true, 16), (16, true, 10), (17, true, 22), (18, true, 16), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 16), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 2), (30, true, 1), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 2), (35, true, 1), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 5), (41, true, 5), (42, true, 5), (44, true, 5), (48, true, 10), (49, true, 8), (50, true, 5), (51, true, 3), (52, true, 7), (53, true, 1), (54, true, 12), (59, true, 10), (60, true, 10), (61, true, 11), (62, true, 4), (65, true, 15), (70, true, 8), (71, true, 2), (73, true, 8), (74, true, 7), (76, true, 10), (89, true, 10), (94, true, 5), (95, true, 16), (96, true, 16), (97, true, 16), (98, true, 13), (99, true, 13), (100, true, 13), (101, true, 10), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 11), (106, true, 3), (108, false, 12), (109, true, 10), (110, true, 20)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1414, false, 3), (1444, false, 3), (1445, false, 3), (1446, false, 3), (1476, false, 3), (1477, false, 3), (1478, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1540, false, 3), (1541, false, 3), (1542, false, 3), (1572, false, 3), (1573, false, 3), (1574, false, 3), (1604, false, 3), (1605, false, 3), (1606, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1644, false, 3), (1646, false, 3), (1652, false, 3), (1654, false, 3), (1656, false, 3), (1668, false, 3), (1669, false, 3), (1670, false, 3), (1700, false, 3), (1701, false, 3), (1702, false, 3), (1732, false, 3), (1733, false, 3), (1734, false, 3), (1764, false, 3), (1765, false, 3), (1766, false, 3), (1796, false, 3), (1797, false, 3), (1798, false, 3), (1828, false, 3), (1829, false, 3), (1830, false, 3), (1860, false, 3), (1861, false, 3), (1862, false, 3), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1900, false, 3), (1902, false, 3), (1908, false, 3), (1910, false, 3), (1912, false, 3), (1924, false, 3), (1925, false, 3), (1926, false, 3), (1956, false, 3), (1957, false, 3), (1958, false, 3), (1988, false, 3), (1989, false, 3), (1990, false, 3), (2020, false, 3), (2021, false, 3), (2022, false, 3), (2052, false, 3), (2053, false, 3), (2054, false, 3), (2084, false, 3), (2085, false, 3), (2086, false, 3), (2116, false, 3), (2117, false, 3), (2118, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a7l5edge_R255J229t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse3)
    (cert := [(0, true, 70), (3, true, 10), (5, true, 5), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 10), (44, true, 5), (45, true, 70), (46, true, 60), (49, true, 5), (50, true, 5), (55, true, 5), (56, true, 10), (61, true, 6), (62, true, 6), (63, true, 3), (64, true, 6), (65, true, 6), (66, true, 3), (67, true, 1), (68, true, 11), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 10), (78, true, 10), (80, true, 10), (82, true, 10), (84, true, 10), (85, true, 10), (88, true, 20), (90, true, 5), (92, true, 5), (93, true, 5), (95, true, 10), (97, true, 10), (99, true, 10), (101, true, 5), (107, true, 70), (108, true, 5), (110, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a7l5edge_R255J229t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R255J229t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 255 229 2 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R255J229t2_sparse3)
    (cert := [(0, true, 1), (2, true, 2), (4, true, 1), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 9), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 2), (44, true, 1), (47, true, 12), (48, true, 2), (49, true, 1), (50, true, 1), (55, true, 1), (56, true, 2), (58, true, 12), (61, true, 1), (63, true, 2), (65, true, 1), (66, true, 2), (69, true, 1), (70, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 2), (77, true, 2), (79, true, 2), (81, true, 2), (83, true, 2), (85, true, 2), (87, true, 4), (90, true, 1), (92, true, 1), (93, true, 1), (96, true, 2), (97, true, 2), (98, true, 2), (101, true, 2), (108, true, 1), (110, true, 14), (111, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a7l5edge_R255J229t2_sparse3_subset r hr

