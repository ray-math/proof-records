import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J229T2R253J229T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 229 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 229 2 ++ [⟨[(632, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J229t2_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 6), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (28, true, 2), (30, true, 2), (43, true, 1), (44, true, 1), (48, true, 2), (49, true, 2), (50, true, 4), (65, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (73, true, 2), (76, true, 2), (78, true, 2), (83, true, 2), (89, true, 1), (91, true, 1), (94, true, 2), (98, true, 1), (99, true, 1), (101, true, 2), (103, true, 1), (104, true, 1), (105, true, 1), (107, true, 2), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (173, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R253J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R253J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 229 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 253 229 2 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R253J229t2_sparse0)
    (cert := [(0, true, 56), (3, true, 54), (5, true, 56), (6, true, 54), (7, true, 54), (8, true, 54), (12, true, 54), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 26), (28, true, 28), (29, true, 36), (30, true, 18), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (44, true, 54), (45, true, 2), (46, true, 2), (47, true, 30), (48, true, 24), (49, true, 54), (51, true, 54), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 54), (66, true, 2), (67, true, 2), (68, true, 54), (69, true, 20), (70, true, 56), (71, true, 32), (72, true, 44), (74, true, 10), (75, true, 6), (76, true, 62), (77, true, 44), (78, true, 8), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (84, true, 54), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (90, true, 54), (92, true, 2), (93, true, 2), (95, true, 54), (96, true, 2), (97, true, 2), (98, true, 54), (100, true, 12), (101, true, 22), (102, true, 20), (104, true, 54), (105, true, 27), (106, true, 58), (107, true, 58), (108, true, 58), (109, true, 56), (110, true, 56), (111, true, 56), (112, true, 58), (113, true, 58), (114, true, 58), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (129, true, 2), (130, true, 2), (131, true, 2), (132, true, 2), (133, true, 2), (134, true, 2), (135, true, 2), (136, true, 2), (137, true, 2), (138, true, 2), (139, true, 2), (140, true, 2), (141, true, 2), (142, true, 2), (143, true, 2), (144, true, 2), (145, true, 2), (146, true, 2), (147, true, 2), (148, true, 2), (149, true, 2), (150, true, 2), (151, true, 2), (152, true, 2), (153, true, 2), (154, true, 2), (155, true, 2), (156, true, 2), (157, true, 2), (158, true, 2), (159, true, 2), (160, true, 2), (161, true, 2), (162, true, 2), (163, true, 2), (164, true, 2), (165, true, 2), (166, true, 2), (167, true, 2), (168, true, 2), (169, true, 2), (170, true, 2), (171, true, 2), (172, true, 2), (173, true, 54)])
    (bcert := [(1380, false, 2), (1381, false, 2), (1384, false, 2), (1388, false, 2), (1396, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1444, false, 2), (1445, false, 2), (1476, false, 2), (1477, false, 2), (1508, false, 2), (1509, false, 2), (1540, false, 2), (1541, false, 2), (1572, false, 2), (1573, false, 2), (1604, false, 2), (1605, false, 2), (1636, false, 2), (1637, false, 2), (1640, false, 2), (1644, false, 2), (1652, false, 2), (1656, false, 2), (1668, false, 2), (1669, false, 2), (1700, false, 2), (1701, false, 2), (1732, false, 2), (1733, false, 2), (1764, false, 2), (1765, false, 2), (1796, false, 2), (1797, false, 2), (1828, false, 2), (1829, false, 2), (1860, false, 2), (1861, false, 2), (1892, false, 2), (1893, false, 2), (1896, false, 2), (1900, false, 2), (1908, false, 2), (1912, false, 2), (1924, false, 2), (1925, false, 2), (1956, false, 2), (1957, false, 2), (1988, false, 2), (1989, false, 2), (2020, false, 2), (2021, false, 2), (2052, false, 2), (2053, false, 2), (2084, false, 2), (2085, false, 2), (2116, false, 2), (2117, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R253J229t2_sparse0_subset r hr

