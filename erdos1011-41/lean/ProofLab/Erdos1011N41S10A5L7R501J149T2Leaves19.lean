import ProofLab.Erdos1011N41S10A5L7R501J149T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(757, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(757, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse19)
    (cert := [(0, true, 133), (1, true, 21), (2, true, 17), (3, true, 44), (4, true, 5), (5, true, 138), (6, true, 5), (7, true, 18), (8, true, 60), (9, true, 138), (10, true, 72), (11, true, 114), (12, true, 138), (13, true, 119), (14, true, 114), (15, true, 5), (16, true, 57), (17, true, 52), (18, true, 5), (19, true, 9), (20, true, 10), (21, true, 1), (22, true, 13), (23, true, 9), (24, true, 14), (25, true, 10), (26, true, 6), (27, true, 10), (28, true, 9), (29, true, 5), (30, true, 15), (31, true, 57), (32, true, 5), (33, true, 9), (34, true, 5), (35, true, 19), (36, true, 19), (37, true, 24), (38, true, 15), (39, true, 9), (40, true, 5), (41, true, 5), (42, true, 6), (43, true, 7), (44, true, 13), (45, true, 8), (46, true, 2), (47, true, 5), (48, true, 9), (49, true, 5), (50, true, 10), (51, true, 24), (52, true, 19), (53, true, 24), (55, true, 20), (61, true, 128), (62, true, 133), (63, true, 123), (64, true, 6), (65, true, 10), (66, true, 9), (67, true, 1), (68, true, 57), (69, true, 57), (70, true, 1), (71, true, 19), (72, true, 133), (73, true, 19), (74, true, 57), (75, true, 57), (76, true, 52), (77, true, 119), (78, true, 9), (79, true, 1), (80, true, 15), (81, true, 5), (82, true, 114), (83, true, 114), (84, true, 114), (85, true, 4), (86, true, 114), (87, true, 5), (88, true, 5), (89, true, 1), (90, true, 15), (91, true, 5), (92, true, 6), (93, true, 10), (94, true, 9), (95, true, 57), (96, true, 5), (97, true, 57), (98, true, 15), (99, true, 114), (100, true, 47), (101, true, 10), (102, true, 5), (103, true, 9), (104, true, 5), (105, true, 5), (106, true, 5), (107, true, 10), (108, true, 15), (109, true, 9), (110, true, 5), (111, true, 5), (112, true, 6), (113, true, 20), (114, true, 10), (115, true, 5), (116, true, 9), (117, true, 10), (118, true, 5), (119, true, 6), (120, true, 6), (121, true, 57), (122, true, 133), (123, true, 107), (124, true, 129), (125, true, 129), (126, true, 114), (127, true, 14), (128, true, 9), (129, true, 10), (130, true, 10), (131, true, 6), (132, true, 10), (133, true, 9), (134, true, 15), (135, true, 9), (136, true, 15), (137, true, 9), (138, true, 6), (139, true, 20), (140, true, 10), (141, true, 9), (142, true, 6), (143, true, 20), (144, true, 10), (145, true, 6), (146, true, 10), (147, true, 9), (148, true, 1), (149, true, 1), (150, true, 9), (151, true, 1), (152, true, 15), (153, true, 5), (154, true, 4), (155, true, 5), (156, true, 5), (157, true, 1), (158, true, 15), (159, true, 5), (160, true, 6), (161, true, 10), (162, true, 9), (163, true, 5), (164, true, 15), (165, true, 5), (166, true, 9), (167, true, 5), (168, true, 5), (169, true, 5), (170, true, 10), (171, true, 15), (172, true, 9), (173, true, 5), (174, true, 5), (175, true, 6), (176, true, 20), (177, true, 10), (178, true, 5), (179, true, 9), (180, true, 10), (181, true, 5), (182, true, 6), (183, true, 6), (184, true, 4), (185, true, 10), (186, true, 5), (187, true, 5), (188, true, 9), (189, true, 5), (190, false, 6), (191, false, 10), (192, true, 384), (195, true, 342)])
    (bcert := [(1126, false, 10), (1132, false, 4), (1133, false, 4), (1142, false, 10), (1158, false, 10), (1164, false, 4), (1165, false, 4), (1190, false, 10), (1196, false, 4), (1254, false, 10), (1260, false, 4), (1270, false, 1), (1286, false, 10), (1292, false, 4), (1382, false, 10), (1388, false, 4), (1414, false, 10), (1420, false, 4), (1446, false, 10), (1452, false, 4), (1636, false, 14), (1637, false, 14), (1638, false, 10), (1640, false, 14), (1641, false, 9), (1644, false, 4), (1652, false, 14), (1653, false, 9), (1654, false, 5), (1656, false, 14), (1657, false, 9), (1668, false, 14), (1669, false, 9), (1670, false, 10), (1672, false, 9), (1673, false, 4), (1676, false, 4), (1700, false, 14), (1702, false, 10), (1708, false, 4), (1764, false, 14), (1766, false, 5), (1768, false, 5), (1780, false, 5), (1784, false, 5), (1796, false, 9), (1798, false, 5), (1828, false, 9), (1892, false, 14), (1894, false, 10), (1900, false, 4), (1924, false, 14), (1926, false, 10), (1932, false, 4), (1956, false, 14), (1958, false, 10), (1964, false, 4), (2020, false, 9), (2052, false, 4), (2084, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 2 ++ [⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t2_sparse19)
    (cert := [(12, true, 1), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (190, false, 1), (191, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R501J149t2_sparse19_subset r hr


end ProofLab.Erdos1011N41
