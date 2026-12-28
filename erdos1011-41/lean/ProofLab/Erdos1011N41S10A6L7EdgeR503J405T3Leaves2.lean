import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse2)
    (cert := [(0, true, 40), (1, true, 26), (2, true, 18), (4, true, 33), (6, true, 42), (8, true, 50), (9, true, 42), (10, true, 33), (12, true, 25), (13, true, 50), (14, true, 290), (15, true, 42), (17, true, 298), (18, true, 334), (19, true, 50), (20, true, 21), (21, true, 21), (24, true, 21), (25, true, 8), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 12), (32, true, 4), (33, true, 8), (34, true, 10), (35, true, 2), (36, true, 8), (37, true, 16), (38, true, 8), (39, true, 12), (40, true, 16), (41, true, 4), (42, true, 4), (43, true, 8), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 244), (53, true, 16), (54, true, 2), (55, true, 6), (56, true, 12), (57, true, 16), (58, true, 50), (59, true, 21), (60, true, 50), (62, true, 63), (64, true, 12), (65, true, 303), (68, true, 46), (69, true, 17), (70, true, 4), (72, true, 32), (73, true, 4), (75, true, 6), (76, true, 21), (77, true, 42), (81, true, 63), (82, true, 42), (84, true, 4), (85, true, 4), (86, true, 280), (87, true, 4), (88, true, 8), (89, true, 4), (90, true, 8), (91, true, 8), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 12), (98, true, 5), (99, true, 3), (100, true, 12), (101, true, 12), (102, true, 4), (103, true, 4), (113, true, 42), (116, true, 4), (117, true, 4), (118, true, 4), (119, true, 12), (120, true, 8), (121, true, 12), (122, true, 12), (123, true, 21), (124, true, 50), (125, true, 54), (126, true, 58), (127, true, 54), (128, true, 58), (129, true, 54), (130, true, 50), (131, true, 42), (132, true, 4), (133, true, 4), (134, true, 4), (135, true, 8), (136, true, 8), (137, true, 12), (138, true, 4), (139, true, 4), (140, true, 4), (141, true, 4), (142, true, 8), (143, true, 12), (144, true, 4), (145, true, 4), (146, true, 4), (147, true, 4), (148, true, 4), (149, true, 8), (150, true, 4), (151, true, 8), (152, true, 8), (153, true, 4), (154, true, 4), (155, true, 4), (156, true, 4), (157, true, 4), (158, true, 12), (159, true, 8), (160, true, 12), (161, true, 12), (162, true, 4), (163, true, 4), (164, true, 4), (165, true, 4), (166, true, 4), (167, true, 12), (168, true, 8), (169, true, 12), (170, true, 12), (171, true, 4), (172, true, 4), (173, true, 4), (174, true, 4), (175, false, 280), (176, true, 50), (177, true, 50), (178, true, 12), (179, true, 282), (180, false, 244), (181, false, 46)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1134, false, 4), (1164, false, 4), (1166, false, 4), (1196, false, 4), (1198, false, 4), (1260, false, 4), (1388, false, 4), (1389, false, 4), (1636, false, 4), (1637, false, 4), (1638, false, 4), (1640, false, 4), (1641, false, 4), (1644, false, 4), (1652, false, 4), (1654, false, 4), (1668, false, 4), (1670, false, 4), (1700, false, 4), (1716, false, 4), (1764, false, 4), (1765, false, 4), (1766, false, 4), (1768, false, 4), (1769, false, 4), (1772, false, 4), (1796, false, 4), (1798, false, 4), (1892, false, 4), (1893, false, 4), (1896, false, 4), (1897, false, 4), (2020, false, 4), (2021, false, 4), (2024, false, 4), (2025, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 ++ [⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse2)
    (cert := [(1, true, 1), (3, true, 1), (5, true, 1), (7, true, 1), (9, true, 1), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 11), (20, true, 6), (21, true, 6), (22, true, 4), (23, true, 4), (24, true, 6), (59, true, 6), (61, true, 77), (63, true, 18), (65, true, 6), (66, true, 4), (67, true, 4), (68, true, 18), (71, true, 1), (74, true, 13), (76, true, 6), (78, true, 1), (79, true, 5), (80, true, 23), (83, true, 12), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 1), (108, true, 1), (109, true, 1), (110, true, 1), (111, true, 1), (112, true, 1), (113, true, 1), (114, true, 1), (115, true, 1), (123, true, 6), (131, true, 1), (181, true, 1), (182, false, 77)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse2_subset r hr


end ProofLab.Erdos1011N41
