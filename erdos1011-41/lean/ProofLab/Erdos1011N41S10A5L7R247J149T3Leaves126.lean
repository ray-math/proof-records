import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse126

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf252 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse126)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (14, true, 2), (33, true, 2), (36, true, 2), (39, true, 2), (46, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (61, true, 2), (65, true, 2), (68, true, 2), (70, true, 6), (71, true, 6), (79, true, 2), (91, true, 2), (95, true, 2), (96, true, 2), (100, true, 2), (102, true, 2), (105, true, 4), (109, true, 2), (110, true, 2), (112, true, 4), (115, true, 2), (119, true, 2), (122, true, 2), (125, true, 2), (128, true, 2), (133, true, 1), (137, true, 2), (139, true, 2), (140, true, 2), (187, true, 8), (188, true, 6), (189, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse126_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf253 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse126)
    (cert := [(0, true, 608), (4, true, 633), (5, true, 144), (7, true, 395), (8, true, 702), (10, true, 608), (11, true, 2644), (12, true, 6076), (13, true, 398), (15, true, 6), (16, true, 88), (17, true, 94), (18, true, 25), (19, true, 94), (20, true, 69), (21, true, 126), (22, true, 50), (23, true, 44), (24, true, 163), (25, true, 94), (26, true, 94), (27, true, 188), (28, true, 163), (29, true, 25), (30, true, 94), (31, true, 94), (32, true, 25), (33, true, 210), (34, true, 126), (35, true, 94), (37, true, 210), (38, true, 94), (40, true, 210), (41, true, 126), (42, true, 220), (43, true, 69), (44, true, 126), (45, true, 126), (46, true, 546), (47, true, 94), (48, true, 69), (49, true, 94), (50, true, 94), (51, true, 188), (52, true, 163), (53, true, 514), (54, true, 420), (55, true, 9225), (56, true, 9225), (57, true, 9131), (58, true, 3149), (59, true, 94), (60, true, 5562), (62, true, 210), (63, true, 126), (64, true, 94), (66, true, 210), (67, true, 94), (68, true, 583), (69, true, 633), (70, true, 514), (72, true, 3663), (73, true, 492), (74, true, 126), (75, true, 220), (76, true, 69), (77, true, 126), (78, true, 126), (79, true, 168), (80, true, 168), (81, true, 210), (82, true, 94), (83, true, 69), (84, true, 94), (85, true, 94), (86, true, 188), (87, true, 163), (88, true, 94), (89, true, 94), (90, true, 210), (92, true, 126), (93, true, 126), (94, true, 213), (95, true, 417), (97, true, 126), (98, true, 126), (99, true, 546), (101, true, 210), (103, true, 94), (104, true, 232), (106, true, 398), (107, true, 12), (108, true, 82), (111, true, 210), (113, true, 138), (114, true, 492), (116, true, 42), (117, true, 84), (118, true, 126), (119, true, 126), (120, true, 420), (121, true, 126), (122, true, 640), (123, true, 69), (124, true, 126), (126, true, 546), (127, true, 546), (129, true, 94), (130, true, 69), (131, true, 94), (132, true, 94), (134, true, 126), (135, true, 84), (136, true, 608), (137, true, 608), (138, true, 702), (139, true, 6138), (140, true, 420), (141, true, 94), (142, true, 94), (143, true, 94), (144, true, 69), (145, true, 94), (146, true, 188), (147, true, 163), (148, true, 94), (149, true, 94), (150, true, 94), (151, true, 94), (152, true, 94), (153, true, 69), (154, true, 94), (155, true, 69), (156, true, 94), (157, true, 94), (158, true, 188), (159, true, 163), (160, true, 94), (161, true, 94), (162, true, 94), (163, true, 94), (164, true, 94), (165, true, 69), (166, true, 94), (167, true, 69), (168, true, 94), (169, true, 94), (170, true, 188), (171, true, 163), (172, true, 94), (173, true, 94), (174, true, 94), (175, true, 94), (176, true, 94), (177, true, 69), (178, true, 94), (179, true, 69), (180, true, 94), (181, true, 94), (182, true, 94), (183, true, 25), (184, true, 94), (185, true, 69), (186, true, 94), (187, true, 1730), (188, true, 28515), (189, true, 3945), (190, false, 5562), (191, false, 3243)])
    (bcert := [(1380, false, 94), (1381, false, 94), (1382, false, 94), (1384, false, 94), (1396, false, 94), (1398, false, 25), (1400, false, 94), (1412, false, 94), (1414, false, 94), (1444, false, 94), (1446, false, 94), (1508, false, 94), (1510, false, 25), (1512, false, 94), (1524, false, 94), (1526, false, 25), (1528, false, 94), (1636, false, 94), (1637, false, 94), (1638, false, 94), (1640, false, 94), (1652, false, 94), (1654, false, 25), (1656, false, 94), (1668, false, 94), (1670, false, 94), (1700, false, 94), (1702, false, 94), (1764, false, 94), (1766, false, 25), (1768, false, 94), (1780, false, 94), (1782, false, 25), (1784, false, 94), (1892, false, 94), (1893, false, 94), (1894, false, 94), (1896, false, 94), (1908, false, 94), (1910, false, 25), (1912, false, 94), (1924, false, 94), (1926, false, 94), (1956, false, 94), (1958, false, 94), (2020, false, 94), (2022, false, 25), (2024, false, 94), (2036, false, 94), (2038, false, 25), (2040, false, 94)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse126_subset r hr


end ProofLab.Erdos1011N41
