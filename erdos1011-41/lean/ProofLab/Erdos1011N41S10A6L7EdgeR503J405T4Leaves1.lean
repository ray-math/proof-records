import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse1)
    (cert := [(0, true, 247), (1, true, 73), (3, true, 90), (6, true, 327), (7, true, 294), (10, true, 520), (12, true, 474), (14, true, 524), (15, true, 474), (16, true, 474), (17, true, 574), (18, true, 514), (19, true, 514), (20, true, 237), (21, true, 237), (22, true, 10), (23, true, 237), (24, true, 40), (25, true, 50), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 90), (31, true, 50), (32, true, 70), (33, true, 90), (34, true, 50), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 90), (40, true, 50), (41, true, 70), (42, true, 90), (43, true, 8), (44, true, 42), (45, true, 4), (47, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 90), (53, true, 50), (54, true, 70), (55, true, 90), (56, true, 510), (57, true, 237), (59, true, 514), (60, true, 244), (61, true, 267), (62, true, 200), (63, true, 20), (64, true, 237), (65, true, 307), (66, true, 137), (67, true, 267), (68, true, 30), (70, true, 474), (71, true, 237), (72, true, 267), (73, true, 177), (74, true, 267), (75, true, 484), (76, true, 30), (77, true, 20), (78, true, 50), (80, true, 4), (81, true, 10), (82, true, 30), (83, true, 30), (84, true, 30), (85, true, 60), (86, true, 50), (87, true, 70), (88, true, 26), (89, true, 34), (90, true, 2), (91, true, 18), (92, true, 50), (94, true, 4), (95, true, 10), (96, true, 30), (97, true, 30), (98, true, 30), (99, true, 60), (100, true, 50), (101, true, 70), (102, true, 60), (103, true, 4), (105, true, 4), (106, true, 20), (107, true, 4), (108, true, 50), (110, true, 4), (112, true, 478), (113, true, 10), (115, true, 30), (116, true, 30), (118, true, 30), (119, true, 60), (120, true, 34), (121, true, 16), (122, true, 70), (123, true, 60), (126, true, 4), (127, true, 233), (128, true, 230), (129, true, 574), (130, true, 574), (131, true, 574), (132, true, 574), (133, true, 524), (134, true, 524), (135, true, 474), (136, true, 30), (137, true, 10), (138, true, 10), (139, true, 10), (140, true, 10), (141, true, 50), (142, true, 70), (143, true, 10), (144, true, 10), (145, true, 10), (146, true, 50), (147, true, 70), (148, true, 10), (149, true, 10), (150, true, 10), (151, true, 50), (152, true, 70), (153, true, 20), (154, true, 30), (155, true, 10), (156, true, 30), (157, true, 20), (158, true, 50), (159, true, 10), (160, true, 30), (161, true, 30), (162, true, 30), (163, true, 60), (164, true, 50), (165, true, 70), (166, true, 60), (167, true, 20), (168, true, 50), (169, true, 10), (170, true, 30), (171, true, 30), (172, true, 30), (173, true, 60), (174, true, 50), (175, true, 70), (176, true, 60), (177, true, 20), (178, true, 50), (179, true, 10), (180, true, 30), (181, true, 30), (182, true, 30), (183, true, 60), (184, true, 50), (185, true, 70), (186, true, 60), (187, true, 10), (188, true, 20), (189, true, 10), (190, true, 20), (191, true, 30), (192, true, 10), (193, true, 10), (194, true, 510), (196, true, 514)])
    (bcert := [(1132, false, 20), (1133, false, 20), (1134, false, 20), (1164, false, 20), (1166, false, 20), (1196, false, 20), (1198, false, 20), (1260, false, 20), (1261, false, 20), (1388, false, 20), (1389, false, 20), (1516, false, 20), (1517, false, 20), (1636, false, 30), (1637, false, 30), (1638, false, 30), (1640, false, 30), (1641, false, 30), (1644, false, 20), (1646, false, 10), (1652, false, 30), (1668, false, 30), (1670, false, 20), (1700, false, 30), (1716, false, 30), (1764, false, 30), (1765, false, 30), (1768, false, 30), (1769, false, 30), (1892, false, 30), (1893, false, 30), (1896, false, 30), (1897, false, 30), (2020, false, 30), (2021, false, 30), (2024, false, 30), (2025, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse1)
    (cert := [(0, true, 10), (2, true, 5), (4, true, 10), (5, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (11, true, 10), (12, true, 5), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 5), (21, true, 5), (23, true, 5), (45, true, 5), (46, true, 5), (48, true, 5), (56, true, 10), (57, true, 5), (58, true, 50), (60, true, 6), (61, true, 6), (62, true, 3), (64, true, 5), (65, true, 6), (66, true, 3), (67, true, 6), (69, true, 1), (70, true, 11), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 10), (79, true, 10), (93, true, 10), (104, true, 10), (105, true, 10), (107, true, 10), (109, true, 10), (111, true, 20), (114, true, 5), (117, true, 5), (124, true, 5), (125, true, 5), (130, true, 5), (133, true, 10), (134, true, 5), (135, true, 10), (194, true, 10), (195, true, 5), (196, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t4_sparse1_subset r hr


end ProofLab.Erdos1011N41
