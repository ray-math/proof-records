import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T2R255J229T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse2)
    (cert := [(1, true, 60), (3, true, 60), (4, true, 60), (8, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (31, true, 50), (34, true, 30), (35, true, 30), (36, true, 30), (37, true, 50), (41, true, 50), (44, true, 140), (48, true, 60), (49, true, 200), (50, true, 200), (51, true, 50), (55, true, 50), (58, true, 50), (60, true, 440), (62, true, 30), (65, true, 30), (66, true, 30), (68, true, 50), (71, true, 50), (74, true, 50), (78, true, 50), (81, true, 50), (83, true, 36), (84, true, 36), (85, true, 18), (86, true, 30), (87, true, 30), (88, true, 30), (90, true, 60), (93, true, 36), (94, true, 36), (95, true, 18), (96, true, 6), (97, true, 66), (100, true, 50), (102, true, 50), (106, true, 50), (109, true, 10), (111, true, 40), (112, true, 50), (115, true, 50), (119, true, 10), (120, true, 20), (121, true, 20), (123, true, 50), (129, true, 10), (130, true, 40), (133, true, 50), (136, true, 25), (138, true, 5), (140, true, 200), (141, true, 140), (142, true, 60), (144, true, 60), (145, true, 60), (146, true, 60), (147, true, 150), (148, true, 60), (155, false, 440), (156, false, 140), (157, true, 460)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(549, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse2)
    (cert := [(0, true, 20), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (29, true, 8), (34, true, 5), (35, true, 5), (36, true, 5), (38, true, 4), (39, true, 4), (42, true, 8), (45, true, 20), (46, true, 20), (47, true, 20), (52, true, 8), (56, true, 8), (58, true, 8), (60, true, 70), (62, true, 5), (65, true, 5), (66, true, 5), (68, true, 8), (71, true, 8), (74, true, 8), (78, true, 8), (81, true, 2), (82, true, 6), (83, true, 6), (84, true, 6), (85, true, 3), (86, true, 6), (87, true, 6), (88, true, 3), (89, true, 1), (90, true, 11), (93, true, 5), (94, true, 5), (95, true, 5), (97, true, 10), (100, true, 8), (102, true, 8), (106, true, 8), (109, true, 8), (112, true, 8), (115, true, 8), (120, true, 8), (123, true, 8), (129, true, 4), (130, true, 4), (132, true, 2), (135, true, 6), (136, true, 3), (137, true, 2), (139, true, 20), (140, true, 10), (141, true, 2), (142, true, 10), (143, true, 20), (144, true, 20), (145, true, 20), (146, true, 20), (147, true, 20), (155, false, 70), (156, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse2)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 2), (5, true, 10), (7, true, 10), (9, true, 8), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (29, true, 8), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 6), (40, true, 2), (42, true, 8), (53, true, 4), (54, true, 4), (56, true, 8), (57, true, 2), (58, true, 2), (59, true, 4), (61, true, 10), (62, true, 5), (63, true, 70), (65, true, 5), (66, true, 5), (69, true, 8), (72, true, 8), (75, true, 8), (80, true, 8), (81, true, 8), (83, true, 6), (84, true, 6), (85, true, 3), (86, true, 6), (87, true, 6), (88, true, 3), (89, true, 1), (90, true, 11), (93, true, 5), (94, true, 5), (95, true, 5), (97, true, 10), (101, true, 8), (103, true, 8), (105, true, 4), (107, true, 2), (108, true, 2), (109, true, 8), (114, true, 8), (116, true, 8), (118, true, 8), (125, true, 6), (126, true, 2), (127, true, 8), (135, true, 8), (136, true, 3), (137, true, 2), (139, true, 10), (143, true, 10), (144, true, 2), (145, true, 10), (146, true, 10), (147, true, 10), (155, true, 10), (156, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 2 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(584, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t2_sparse2)
    (cert := [(0, true, 289), (5, true, 238), (6, true, 289), (10, true, 289), (11, true, 238), (12, true, 238), (13, true, 238), (15, true, 51), (16, true, 51), (17, true, 51), (18, true, 51), (19, true, 51), (20, true, 51), (21, true, 51), (22, true, 51), (23, true, 51), (24, true, 34), (25, true, 17), (26, true, 34), (27, true, 17), (28, true, 51), (30, true, 112), (32, true, 51), (33, true, 51), (34, true, 119), (35, true, 119), (36, true, 119), (38, true, 14), (39, true, 98), (43, true, 112), (61, true, 238), (62, true, 119), (64, true, 238), (65, true, 119), (66, true, 119), (67, true, 204), (70, true, 112), (73, true, 112), (76, true, 14), (77, true, 98), (79, true, 112), (82, true, 112), (83, true, 221), (84, true, 136), (86, true, 170), (87, true, 17), (88, true, 170), (91, true, 85), (92, true, 153), (93, true, 170), (94, true, 170), (95, true, 17), (97, true, 85), (98, true, 153), (99, true, 112), (104, true, 112), (105, true, 112), (110, true, 98), (111, true, 14), (113, true, 112), (116, true, 112), (117, true, 112), (122, true, 14), (124, true, 14), (125, true, 56), (126, true, 28), (128, true, 112), (131, true, 42), (134, true, 70), (136, true, 56), (138, true, 63), (139, true, 340), (140, true, 340), (141, true, 340), (142, true, 177), (143, true, 289), (144, true, 289), (145, true, 340), (146, true, 340), (147, true, 340), (149, true, 51), (150, true, 51), (151, true, 51), (153, true, 204), (155, true, 238), (156, true, 238), (159, false, 112), (164, false, 112), (165, false, 112)])
    (bcert := [(1380, false, 51), (1381, false, 51), (1382, false, 51), (1384, false, 51), (1388, false, 51), (1390, false, 51), (1396, false, 51), (1398, false, 51), (1400, false, 51), (1412, false, 51), (1413, false, 51), (1414, false, 51), (1444, false, 51), (1445, false, 51), (1446, false, 51), (1476, false, 51), (1477, false, 51), (1478, false, 51), (1508, false, 51), (1509, false, 51), (1510, false, 51), (1540, false, 51), (1541, false, 51), (1542, false, 51), (1572, false, 51), (1573, false, 51), (1574, false, 51), (1604, false, 51), (1605, false, 51), (1606, false, 51), (1636, false, 51), (1637, false, 51), (1638, false, 51), (1640, false, 51), (1644, false, 51), (1646, false, 51), (1652, false, 51), (1654, false, 51), (1656, false, 51), (1668, false, 51), (1669, false, 51), (1670, false, 51), (1700, false, 51), (1701, false, 51), (1702, false, 51), (1732, false, 51), (1733, false, 51), (1734, false, 51), (1764, false, 51), (1765, false, 51), (1766, false, 51), (1796, false, 51), (1797, false, 51), (1798, false, 51), (1828, false, 51), (1829, false, 51), (1830, false, 51), (1860, false, 51), (1861, false, 51), (1862, false, 51), (1892, false, 51), (1893, false, 51), (1894, false, 51), (1896, false, 51), (1900, false, 51), (1902, false, 51), (1908, false, 51), (1910, false, 51), (1912, false, 51), (1924, false, 51), (1925, false, 51), (1926, false, 51), (1956, false, 51), (1957, false, 51), (1958, false, 51), (1988, false, 51), (1989, false, 51), (1990, false, 51), (2020, false, 51), (2021, false, 51), (2022, false, 51), (2052, false, 51), (2053, false, 51), (2054, false, 51), (2084, false, 51), (2085, false, 51), (2086, false, 51), (2116, false, 51)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R255J229t2_sparse2_subset r hr

