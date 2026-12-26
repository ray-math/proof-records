import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t2_sparse1)
    (cert := [(0, true, 3), (3, true, 34), (5, true, 13), (9, true, 37), (10, true, 34), (11, true, 34), (12, true, 34), (14, true, 34), (15, true, 34), (18, true, 34), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (26, true, 6), (27, true, 17), (28, true, 17), (29, true, 17), (30, true, 3), (31, true, 3), (33, true, 3), (34, true, 3), (36, true, 3), (38, true, 3), (41, true, 34), (43, true, 3), (44, true, 136), (46, true, 17), (48, true, 34), (49, true, 17), (50, true, 17), (53, true, 3), (55, true, 3), (57, true, 3), (58, true, 3), (60, true, 3), (62, true, 3), (65, true, 34), (69, true, 3), (70, true, 20), (71, true, 20), (72, true, 11), (73, true, 13), (74, true, 20), (75, true, 18), (77, true, 27), (78, true, 7), (79, true, 20), (80, true, 20), (81, true, 11), (83, true, 34), (85, true, 3), (87, true, 3), (90, true, 34), (94, true, 1), (95, true, 2), (97, true, 3), (100, true, 34), (104, true, 3), (108, true, 34), (112, true, 2), (113, true, 1), (116, true, 34), (119, true, 34), (124, true, 17), (125, true, 40), (126, true, 40), (127, true, 40), (128, true, 37), (129, true, 37), (130, true, 37), (131, true, 40), (132, true, 40), (133, true, 40), (134, true, 34), (135, true, 3), (136, true, 3), (137, true, 3), (138, true, 3), (139, true, 3), (140, true, 3), (141, true, 3), (142, true, 3), (143, true, 3), (144, true, 3), (145, true, 3), (146, true, 3), (147, true, 3), (148, true, 3), (149, true, 3), (150, true, 3), (151, true, 3), (152, true, 3), (153, true, 3), (154, true, 3), (155, true, 3), (156, true, 3), (157, true, 3), (158, false, 136), (159, true, 34)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1444, false, 3), (1445, false, 3), (1476, false, 3), (1477, false, 3), (1508, false, 3), (1509, false, 3), (1540, false, 3), (1541, false, 3), (1572, false, 3), (1573, false, 3), (1604, false, 3), (1605, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1644, false, 3), (1646, false, 3), (1652, false, 3), (1654, false, 3), (1656, false, 3), (1668, false, 3), (1669, false, 3), (1700, false, 3), (1701, false, 3), (1732, false, 3), (1733, false, 3), (1764, false, 3), (1765, false, 3), (1796, false, 3), (1797, false, 3), (1828, false, 3), (1829, false, 3), (1860, false, 3), (1861, false, 3), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1900, false, 3), (1902, false, 3), (1908, false, 3), (1910, false, 3), (1912, false, 3), (1924, false, 3), (1925, false, 3), (1956, false, 3), (1957, false, 3), (1988, false, 3), (1989, false, 3), (2020, false, 3), (2021, false, 3), (2052, false, 3), (2053, false, 3), (2084, false, 3), (2085, false, 3), (2116, false, 3), (2117, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R255J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t2_sparse1)
    (cert := [(0, true, 3), (3, true, 34), (5, true, 13), (9, true, 37), (10, true, 34), (11, true, 34), (12, true, 34), (14, true, 34), (15, true, 34), (18, true, 34), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (26, true, 6), (27, true, 17), (28, true, 17), (29, true, 17), (30, true, 3), (31, true, 3), (33, true, 3), (34, true, 3), (36, true, 3), (38, true, 3), (42, true, 34), (43, true, 3), (45, true, 34), (46, true, 17), (47, true, 136), (49, true, 17), (50, true, 17), (53, true, 3), (55, true, 3), (57, true, 3), (58, true, 3), (60, true, 3), (62, true, 3), (66, true, 34), (69, true, 3), (70, true, 20), (71, true, 20), (72, true, 11), (73, true, 13), (74, true, 20), (75, true, 18), (77, true, 27), (78, true, 7), (79, true, 20), (80, true, 20), (81, true, 11), (83, true, 34), (85, true, 3), (87, true, 3), (91, true, 34), (94, true, 1), (95, true, 2), (97, true, 3), (102, true, 34), (104, true, 3), (109, true, 34), (112, true, 2), (113, true, 1), (115, true, 34), (120, true, 34), (124, true, 17), (125, true, 40), (126, true, 40), (127, true, 40), (128, true, 37), (129, true, 37), (130, true, 37), (131, true, 40), (132, true, 40), (133, true, 40), (134, true, 34), (135, true, 3), (136, true, 3), (137, true, 3), (138, true, 3), (139, true, 3), (140, true, 3), (141, true, 3), (142, true, 3), (143, true, 3), (144, true, 3), (145, true, 3), (146, true, 3), (147, true, 3), (148, true, 3), (149, true, 3), (150, true, 3), (151, true, 3), (152, true, 3), (153, true, 3), (154, true, 3), (155, true, 3), (156, true, 3), (157, true, 3), (158, true, 34), (159, false, 136)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1444, false, 3), (1445, false, 3), (1476, false, 3), (1477, false, 3), (1508, false, 3), (1509, false, 3), (1540, false, 3), (1541, false, 3), (1572, false, 3), (1573, false, 3), (1604, false, 3), (1605, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1644, false, 3), (1646, false, 3), (1652, false, 3), (1654, false, 3), (1656, false, 3), (1668, false, 3), (1669, false, 3), (1700, false, 3), (1701, false, 3), (1732, false, 3), (1733, false, 3), (1764, false, 3), (1765, false, 3), (1796, false, 3), (1797, false, 3), (1828, false, 3), (1829, false, 3), (1860, false, 3), (1861, false, 3), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1900, false, 3), (1902, false, 3), (1908, false, 3), (1910, false, 3), (1912, false, 3), (1924, false, 3), (1925, false, 3), (1956, false, 3), (1957, false, 3), (1988, false, 3), (1989, false, 3), (2020, false, 3), (2021, false, 3), (2052, false, 3), (2053, false, 3), (2084, false, 3), (2085, false, 3), (2116, false, 3), (2117, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R255J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t2_sparse1)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (4, true, 60), (7, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (15, true, 60), (16, true, 60), (25, true, 5), (27, true, 30), (28, true, 30), (29, true, 30), (32, true, 5), (35, true, 5), (37, true, 5), (39, true, 5), (40, true, 5), (41, true, 35), (42, true, 30), (45, true, 60), (46, true, 30), (48, true, 60), (49, true, 30), (50, true, 30), (51, true, 435), (56, true, 5), (59, true, 5), (61, true, 5), (63, true, 5), (64, true, 5), (67, true, 65), (70, true, 36), (71, true, 36), (72, true, 18), (73, true, 30), (74, true, 30), (75, true, 30), (77, true, 60), (79, true, 36), (80, true, 36), (81, true, 18), (82, true, 6), (83, true, 66), (84, true, 5), (86, true, 5), (88, true, 5), (89, true, 5), (92, true, 65), (96, true, 5), (98, true, 5), (99, true, 5), (103, true, 65), (105, true, 5), (106, true, 5), (107, true, 10), (111, true, 55), (114, true, 5), (117, true, 65), (121, true, 65), (123, true, 5), (124, true, 25), (126, true, 60), (128, true, 60), (130, true, 60), (131, true, 55), (132, true, 60), (133, true, 60), (158, true, 60), (159, true, 60), (160, false, 435)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R255J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t2_sparse1)
    (cert := [(0, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (17, true, 10), (18, true, 10), (27, true, 5), (28, true, 5), (29, true, 5), (41, true, 10), (45, true, 10), (46, true, 5), (48, true, 10), (49, true, 5), (50, true, 5), (52, true, 10), (54, true, 60), (68, true, 10), (70, true, 6), (71, true, 6), (72, true, 3), (73, true, 6), (74, true, 6), (75, true, 3), (76, true, 1), (77, true, 11), (79, true, 5), (80, true, 5), (81, true, 5), (83, true, 10), (93, true, 10), (101, true, 10), (110, true, 10), (118, true, 10), (122, true, 10), (124, true, 5), (125, true, 10), (126, true, 10), (127, true, 10), (131, true, 10), (132, true, 10), (133, true, 10), (158, true, 10), (159, true, 10), (160, true, 10), (161, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R255J229t2_sparse1_subset r hr

