import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R509J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R509J229t2_sparse0)
    (cert := [(0, true, 2), (7, true, 1), (11, true, 2), (13, true, 1), (14, true, 2), (15, true, 2), (16, true, 6), (21, true, 2), (22, true, 1), (23, true, 4), (24, true, 4), (31, true, 1), (32, true, 2), (33, true, 2), (36, true, 4), (71, true, 1), (75, true, 31), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (83, true, 6), (84, true, 6), (89, true, 5), (93, true, 5), (96, true, 5), (99, true, 5), (101, true, 2), (102, true, 2), (103, true, 1), (104, true, 2), (105, true, 2), (106, true, 1), (107, true, 13), (111, true, 1), (113, true, 1), (115, true, 1), (116, true, 1), (118, true, 4), (121, true, 12), (122, true, 6), (123, true, 6), (124, true, 8), (126, true, 6), (129, true, 2), (130, true, 10), (134, true, 1), (137, true, 1), (140, true, 1), (143, true, 1), (146, true, 1), (147, true, 1), (148, true, 1), (149, true, 3), (152, true, 1), (153, true, 2), (155, true, 2), (156, true, 2), (158, true, 2), (159, true, 2), (160, true, 2), (161, true, 1), (193, false, 6), (194, false, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R509J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R509J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R509J229t2_sparse0)
    (cert := [(0, true, 14), (1, true, 7), (2, true, 3), (3, true, 9), (4, true, 3), (5, true, 5), (7, true, 6), (8, true, 1), (11, true, 15), (13, true, 14), (14, true, 14), (15, true, 14), (17, true, 14), (20, true, 14), (21, true, 14), (23, true, 7), (24, true, 7), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (35, true, 1), (36, true, 7), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (76, true, 14), (77, true, 7), (78, true, 1), (79, true, 12), (80, true, 8), (81, true, 7), (82, true, 7), (84, true, 14), (87, true, 1), (88, true, 1), (91, true, 1), (92, true, 1), (95, true, 1), (98, true, 1), (108, true, 14), (115, true, 1), (118, true, 7), (119, true, 3), (120, true, 3), (121, true, 15), (124, true, 14), (126, true, 7), (130, true, 14), (132, true, 1), (133, true, 1), (135, true, 1), (136, true, 1), (138, true, 1), (141, true, 1), (150, true, 7), (152, true, 12), (153, true, 6), (154, true, 12), (155, true, 14), (156, true, 14), (157, true, 14), (158, true, 15), (159, true, 15), (160, true, 15), (161, true, 8), (162, true, 1), (163, true, 1), (164, true, 1), (165, true, 1), (166, true, 1), (167, true, 1), (168, true, 1), (169, true, 1), (170, true, 1), (171, true, 1), (172, true, 1), (173, true, 1), (174, true, 1), (175, true, 1), (176, true, 1), (177, true, 1), (178, true, 1), (179, true, 1), (180, true, 1), (181, true, 1), (182, true, 1), (183, true, 1), (184, true, 1), (185, true, 1), (186, true, 1), (187, true, 1), (188, true, 1), (189, true, 1), (190, true, 1), (191, true, 1), (193, false, 7), (194, true, 14)])
    (bcert := [(1636, false, 1), (1637, false, 1), (1640, false, 1), (1644, false, 1), (1645, false, 1), (1652, false, 1), (1656, false, 1), (1668, false, 1), (1669, false, 1), (1676, false, 1), (1677, false, 1), (1700, false, 1), (1701, false, 1), (1708, false, 1), (1709, false, 1), (1732, false, 1), (1733, false, 1), (1740, false, 1), (1741, false, 1), (1764, false, 1), (1765, false, 1), (1772, false, 1), (1773, false, 1), (1796, false, 1), (1797, false, 1), (1804, false, 1), (1805, false, 1), (1828, false, 1), (1829, false, 1), (1836, false, 1), (1837, false, 1), (1860, false, 1), (1861, false, 1), (1868, false, 1), (1869, false, 1), (1892, false, 1), (1893, false, 1), (1896, false, 1), (1900, false, 1), (1901, false, 1), (1908, false, 1), (1912, false, 1), (1924, false, 1), (1925, false, 1), (1932, false, 1), (1933, false, 1), (1956, false, 1), (1957, false, 1), (1964, false, 1), (1965, false, 1), (1988, false, 1), (1989, false, 1), (1996, false, 1), (1997, false, 1), (2020, false, 1), (2021, false, 1), (2028, false, 1), (2029, false, 1), (2052, false, 1), (2053, false, 1), (2060, false, 1), (2061, false, 1), (2084, false, 1), (2085, false, 1), (2092, false, 1), (2093, false, 1), (2116, false, 1), (2117, false, 1), (2124, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R509J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R509J229t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R509J229t2_sparse0)
    (cert := [(0, true, 36), (3, true, 22), (4, true, 2), (7, true, 22), (11, true, 36), (12, true, 8), (13, true, 36), (14, true, 36), (15, true, 36), (16, true, 6), (17, true, 16), (20, true, 16), (21, true, 36), (22, true, 20), (23, true, 14), (24, true, 14), (32, true, 34), (33, true, 8), (36, true, 14), (69, true, 8), (71, true, 6), (75, true, 216), (77, true, 14), (78, true, 22), (79, true, 12), (80, true, 22), (81, true, 14), (82, true, 22), (83, true, 12), (84, true, 22), (89, true, 42), (93, true, 42), (96, true, 42), (99, true, 42), (101, true, 36), (103, true, 6), (104, true, 36), (105, true, 6), (107, true, 84), (111, true, 14), (112, true, 14), (115, true, 14), (117, true, 14), (118, true, 14), (119, true, 22), (120, true, 12), (121, true, 22), (124, true, 28), (127, true, 8), (130, true, 28), (134, true, 14), (137, true, 14), (140, true, 14), (143, true, 14), (145, true, 14), (147, true, 14), (148, true, 14), (151, true, 7), (152, true, 36), (153, true, 14), (155, true, 36), (156, true, 36), (157, true, 28), (158, true, 36), (159, true, 36), (160, true, 36), (161, true, 14), (193, true, 8), (194, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R509J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R509J229t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 509 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R509J229t2_sparse0)
    (cert := [(0, true, 4), (2, true, 5), (3, true, 34), (5, true, 17), (6, true, 30), (9, true, 17), (10, true, 30), (11, true, 34), (12, true, 27), (13, true, 95), (14, true, 34), (15, true, 34), (18, true, 34), (19, true, 34), (20, true, 34), (23, true, 17), (24, true, 17), (34, true, 21), (36, true, 17), (69, true, 1), (70, true, 3), (76, true, 34), (77, true, 17), (80, true, 51), (81, true, 17), (82, true, 17), (84, true, 34), (85, true, 61), (86, true, 65), (90, true, 21), (94, true, 21), (97, true, 21), (100, true, 21), (101, true, 21), (105, true, 21), (108, true, 13), (109, true, 8), (110, true, 34), (111, true, 4), (112, true, 4), (114, true, 4), (116, true, 4), (118, true, 17), (120, true, 34), (121, true, 17), (124, true, 7), (125, true, 27), (127, true, 34), (128, true, 14), (131, true, 34), (134, true, 4), (137, true, 4), (139, true, 4), (142, true, 4), (144, true, 4), (147, true, 4), (148, true, 4), (149, true, 13), (152, true, 29), (154, true, 34), (155, true, 34), (156, true, 34), (157, true, 4), (158, true, 34), (159, true, 34), (160, true, 13), (161, true, 34), (192, false, 61), (193, true, 48), (194, true, 34), (195, false, 65)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R509J229t2_sparse0_subset r hr

