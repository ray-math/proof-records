import ProofLab.Erdos1011N41S10A6L5StarR253J229T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t3_sparse2)
    (cert := [(0, true, 69), (2, true, 64), (3, true, 69), (5, true, 69), (6, true, 64), (7, true, 64), (8, true, 64), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 2), (16, true, 3), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (26, true, 64), (27, true, 5), (28, true, 59), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 64), (44, true, 5), (45, true, 5), (46, true, 64), (47, true, 64), (49, true, 64), (50, true, 69), (51, true, 64), (52, true, 206), (53, true, 142), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 5), (69, true, 64), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 59), (74, true, 15), (75, true, 93), (76, true, 10), (77, true, 10), (80, true, 64), (84, true, 59), (85, true, 69), (86, true, 5), (87, true, 5), (88, true, 5), (89, true, 5), (90, true, 64), (92, true, 5), (93, true, 5), (94, true, 5), (95, true, 5), (96, true, 64), (99, true, 5), (100, true, 5), (102, true, 64), (103, true, 5), (104, true, 1), (105, true, 4), (107, true, 64), (108, true, 64), (111, true, 64), (112, true, 32), (113, true, 74), (114, true, 74), (115, true, 74), (116, true, 69), (117, true, 69), (118, true, 69), (119, true, 74), (120, true, 74), (121, true, 74), (123, true, 5), (124, true, 5), (125, true, 5), (126, true, 5), (127, true, 5), (128, true, 5), (129, true, 5), (130, true, 5), (131, true, 5), (132, true, 5), (133, true, 5), (134, true, 5), (135, true, 5), (136, true, 5), (137, true, 5), (138, true, 5), (139, true, 5), (140, true, 5), (141, true, 5), (142, true, 5), (143, true, 5), (144, true, 5), (145, true, 5), (146, true, 5), (147, true, 5), (148, true, 5), (149, true, 5), (150, true, 5), (151, true, 5), (152, true, 5), (153, true, 5), (154, true, 5), (155, true, 5), (156, true, 5), (157, true, 5), (158, true, 5), (159, true, 5), (160, true, 5), (161, true, 5), (162, true, 5), (163, true, 5), (164, true, 5), (165, true, 5), (166, true, 5), (167, true, 5), (168, true, 5), (169, true, 5), (170, true, 5), (171, true, 5), (172, true, 5), (173, true, 5), (174, true, 5), (175, true, 5), (176, true, 5), (177, true, 5), (178, true, 5), (179, true, 5), (180, true, 5), (181, true, 133), (182, false, 142), (184, true, 270)])
    (bcert := [(1380, false, 5), (1381, false, 5), (1384, false, 5), (1388, false, 5), (1396, false, 5), (1400, false, 5), (1412, false, 5), (1413, false, 5), (1444, false, 5), (1445, false, 5), (1476, false, 5), (1477, false, 5), (1508, false, 5), (1509, false, 5), (1540, false, 5), (1541, false, 5), (1572, false, 5), (1573, false, 5), (1604, false, 5), (1605, false, 5), (1636, false, 5), (1637, false, 5), (1640, false, 5), (1644, false, 5), (1652, false, 5), (1656, false, 5), (1668, false, 5), (1669, false, 5), (1700, false, 5), (1701, false, 5), (1732, false, 5), (1733, false, 5), (1764, false, 5), (1765, false, 5), (1796, false, 5), (1797, false, 5), (1828, false, 5), (1829, false, 5), (1860, false, 5), (1861, false, 5), (1892, false, 5), (1893, false, 5), (1896, false, 5), (1900, false, 5), (1908, false, 5), (1912, false, 5), (1924, false, 5), (1925, false, 5), (1956, false, 5), (1957, false, 5), (1988, false, 5), (1989, false, 5), (2020, false, 5), (2021, false, 5), (2052, false, 5), (2053, false, 5), (2084, false, 5), (2085, false, 5), (2116, false, 5), (2117, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t3_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 3 ++ [⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t3_sparse2)
    (cert := [(1, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 5), (25, true, 10), (29, true, 10), (43, true, 10), (46, true, 10), (47, true, 2), (48, true, 8), (49, true, 10), (54, true, 10), (55, true, 10), (68, true, 5), (69, true, 5), (72, true, 10), (75, true, 2), (76, true, 10), (77, true, 8), (78, true, 2), (79, true, 4), (80, true, 4), (81, true, 2), (82, true, 10), (83, true, 12), (90, true, 5), (91, true, 5), (97, true, 5), (98, true, 5), (101, true, 10), (106, true, 10), (109, true, 10), (110, true, 5), (111, true, 5), (112, true, 5), (113, true, 10), (114, true, 10), (115, true, 10), (116, true, 10), (117, true, 10), (119, true, 10), (120, true, 10), (121, true, 10), (122, true, 10), (181, true, 10), (182, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t3_sparse2_subset r hr


end ProofLab.Erdos1011N41
