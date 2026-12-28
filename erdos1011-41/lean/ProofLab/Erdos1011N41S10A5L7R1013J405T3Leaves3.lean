import ProofLab.Erdos1011N41S10A5L7R1013J405T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse3)
    (cert := [(0, true, 19446), (4, true, 3817), (5, true, 14655), (6, true, 14531), (7, true, 15505), (10, true, 1790), (11, true, 2151), (12, true, 8341), (13, true, 8341), (14, true, 3941), (16, true, 10695), (17, true, 7164), (18, true, 7164), (19, true, 8341), (20, true, 8341), (21, true, 4761), (22, true, 10131), (23, true, 10131), (25, true, 974), (26, true, 3941), (27, true, 3941), (29, true, 1261), (30, true, 2680), (31, true, 3941), (33, true, 974), (35, true, 974), (37, true, 974), (38, true, 974), (39, true, 974), (40, true, 3941), (41, true, 3941), (42, true, 2708), (43, true, 1233), (44, true, 2708), (45, true, 1233), (47, true, 974), (49, true, 974), (51, true, 974), (53, true, 974), (54, true, 974), (56, true, 16682), (57, true, 14531), (58, true, 14531), (59, true, 3941), (61, true, 3941), (62, true, 3941), (64, true, 3941), (67, true, 974), (68, true, 895), (69, true, 79), (71, true, 974), (72, true, 974), (73, true, 8341), (74, true, 21822), (76, true, 8341), (77, true, 2813), (78, true, 11105), (79, true, 11105), (80, true, 14531), (81, true, 974), (82, true, 974), (83, true, 974), (84, true, 3941), (86, true, 3941), (88, true, 3941), (90, true, 3941), (91, true, 1177), (92, true, 15505), (94, true, 974), (95, true, 16682), (98, true, 974), (100, true, 974), (101, true, 974), (102, true, 974), (103, true, 974), (104, true, 974), (105, true, 3941), (107, true, 3941), (108, true, 2708), (109, true, 1233), (110, true, 3941), (113, true, 3941), (114, true, 3941), (115, true, 3941), (117, true, 3941), (118, true, 974), (121, true, 974), (122, true, 974), (125, true, 974), (127, true, 974), (129, true, 974), (130, true, 974), (132, true, 974), (133, true, 974), (134, true, 974), (135, true, 974), (136, true, 974), (137, true, 974), (138, true, 3941), (139, true, 3941), (141, true, 3941), (142, true, 3941), (145, true, 3941), (146, true, 2004), (147, true, 1937), (148, true, 214), (149, true, 3727), (151, true, 3941), (152, true, 974), (155, true, 974), (156, true, 974), (158, true, 974), (161, true, 974), (163, true, 974), (164, true, 974), (166, true, 974), (167, true, 974), (168, true, 974), (169, true, 974), (170, true, 974), (171, true, 3941), (173, true, 3941), (174, true, 3941), (175, true, 3941), (177, true, 28), (178, true, 3412), (179, true, 501), (180, true, 974), (183, true, 974), (184, true, 974), (186, true, 974), (188, true, 974), (189, true, 8341), (190, true, 18472), (191, true, 19446), (192, true, 19446), (193, true, 19446), (194, true, 2764), (195, true, 18472), (196, true, 18472), (197, true, 19446), (198, true, 14531), (200, true, 3941), (201, true, 974), (203, false, 21822), (204, true, 29062), (205, true, 14531)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse3)
    (cert := [(0, true, 135), (1, true, 75), (2, true, 26), (3, true, 2), (5, true, 135), (6, true, 90), (7, true, 169), (8, true, 105), (9, true, 105), (10, true, 2), (11, true, 13), (12, true, 59), (13, true, 59), (15, true, 15), (16, true, 55), (17, true, 61), (18, true, 61), (19, true, 59), (20, true, 59), (21, true, 55), (22, true, 61), (23, true, 61), (24, true, 15), (26, true, 15), (27, true, 15), (28, true, 15), (31, true, 15), (32, true, 15), (34, true, 15), (36, true, 15), (38, true, 15), (40, true, 15), (41, true, 15), (43, true, 15), (45, true, 15), (46, true, 15), (48, true, 15), (50, true, 15), (52, true, 64), (53, true, 15), (55, true, 118), (59, true, 15), (60, true, 15), (63, true, 15), (65, true, 15), (66, true, 15), (69, true, 15), (70, true, 15), (72, true, 15), (73, true, 59), (75, true, 105), (76, true, 59), (77, true, 25), (78, true, 76), (79, true, 76), (84, true, 15), (85, true, 15), (87, true, 15), (89, true, 15), (92, true, 118), (93, true, 15), (95, true, 118), (96, true, 15), (97, true, 15), (99, true, 15), (105, true, 15), (106, true, 2), (107, true, 13), (109, true, 15), (111, true, 15), (112, true, 15), (114, true, 15), (116, true, 15), (117, true, 15), (119, true, 15), (120, true, 15), (123, true, 15), (124, true, 15), (126, true, 15), (128, true, 15), (130, true, 15), (131, true, 15), (138, true, 15), (140, true, 15), (141, true, 15), (143, true, 15), (144, true, 15), (147, true, 15), (148, true, 15), (150, true, 15), (152, true, 2), (153, true, 13), (154, true, 15), (157, true, 15), (159, true, 15), (160, true, 15), (162, true, 15), (164, true, 15), (165, true, 15), (172, true, 15), (173, true, 15), (174, true, 15), (176, true, 15), (178, true, 15), (181, true, 15), (182, true, 15), (185, true, 15), (186, true, 15), (187, true, 15), (189, true, 59), (190, true, 60), (191, true, 17), (192, true, 135), (193, true, 135), (194, true, 135), (195, true, 135), (196, true, 199), (197, true, 135), (198, true, 79), (199, true, 15), (200, true, 15), (202, false, 64), (203, true, 105)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse3_subset r hr


end ProofLab.Erdos1011N41
