import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse17)
    (cert := [(0, true, 154), (1, true, 154), (3, true, 154), (4, true, 154), (5, true, 132), (6, true, 154), (7, true, 154), (11, true, 22), (12, true, 154), (13, true, 154), (32, true, 126), (49, true, 126), (56, true, 88), (57, true, 88), (61, true, 88), (63, true, 126), (71, true, 28), (72, true, 28), (75, true, 70), (80, true, 126), (84, true, 28), (86, true, 28), (88, true, 70), (90, true, 1414), (93, true, 154), (95, true, 154), (108, true, 126), (114, true, 66), (115, true, 22), (117, true, 88), (119, true, 44), (120, true, 44), (122, true, 126), (129, true, 126), (135, true, 126), (138, true, 126), (141, true, 66), (142, true, 22), (143, true, 88), (146, true, 88), (148, true, 126), (155, true, 126), (161, true, 126), (164, true, 28), (165, true, 28), (167, true, 70), (169, true, 88), (172, true, 22), (174, true, 132), (175, true, 126), (177, true, 66), (178, true, 44), (180, true, 132), (182, true, 22), (183, true, 154), (184, true, 66), (185, true, 22), (187, true, 22), (188, true, 126), (191, true, 126), (195, true, 126), (198, true, 126), (202, true, 28), (203, true, 14), (204, true, 84), (205, true, 11), (206, true, 49), (207, true, 17), (208, true, 154), (209, true, 154), (212, true, 154), (213, true, 154), (216, false, 1414), (217, true, 154), (218, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse17)
    (cert := [(0, true, 924), (2, true, 224), (4, true, 1148), (8, true, 726), (9, true, 168), (10, true, 378), (11, true, 1106), (12, true, 938), (13, true, 728), (14, true, 316), (15, true, 42), (16, true, 42), (17, true, 14), (18, true, 28), (19, true, 42), (20, true, 42), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 42), (31, true, 1106), (32, true, 316), (33, true, 42), (34, true, 42), (35, true, 42), (36, true, 42), (37, true, 42), (38, true, 42), (39, true, 42), (40, true, 42), (41, true, 42), (42, true, 42), (43, true, 42), (44, true, 42), (45, true, 42), (46, true, 42), (47, true, 42), (48, true, 42), (49, true, 316), (50, true, 1106), (51, true, 42), (52, true, 42), (53, true, 42), (54, true, 42), (55, true, 711), (58, true, 711), (59, true, 42), (60, true, 711), (62, true, 42), (64, true, 790), (65, true, 632), (66, true, 42), (67, true, 42), (68, true, 42), (69, true, 42), (70, true, 42), (73, true, 1106), (74, true, 316), (76, true, 42), (77, true, 42), (78, true, 42), (79, true, 42), (81, true, 948), (82, true, 474), (83, true, 42), (85, true, 158), (86, true, 158), (87, true, 1106), (89, true, 42), (91, true, 1106), (92, true, 5308), (94, true, 13408), (96, true, 42), (97, true, 42), (98, true, 42), (99, true, 42), (100, true, 42), (101, true, 42), (102, true, 42), (103, true, 42), (104, true, 42), (105, true, 42), (106, true, 28), (107, true, 14), (109, true, 1422), (110, true, 42), (111, true, 42), (112, true, 42), (113, true, 42), (115, true, 711), (116, true, 474), (117, true, 237), (118, true, 42), (119, true, 711), (121, true, 42), (123, true, 1422), (124, true, 42), (125, true, 42), (126, true, 42), (127, true, 42), (128, true, 42), (130, true, 1422), (131, true, 42), (132, true, 42), (133, true, 42), (134, true, 42), (136, true, 1422), (137, true, 42), (139, true, 1422), (140, true, 42), (141, true, 711), (143, true, 711), (144, true, 42), (145, true, 711), (147, true, 42), (149, true, 1422), (150, true, 42), (151, true, 42), (152, true, 42), (153, true, 42), (154, true, 42), (156, true, 1422), (157, true, 42), (158, true, 42), (159, true, 42), (160, true, 42), (162, true, 1422), (163, true, 42), (166, true, 1422), (168, true, 42), (169, true, 395), (170, true, 395), (171, true, 380), (172, true, 437), (173, true, 200), (174, true, 326), (176, true, 1422), (177, true, 632), (178, true, 395), (179, true, 1106), (181, true, 42), (183, true, 437), (184, true, 437), (185, true, 437), (186, true, 822), (189, true, 1422), (190, true, 42), (192, true, 1422), (193, true, 42), (194, true, 316), (196, true, 1106), (197, true, 42), (199, true, 1422), (200, true, 42), (201, true, 1422), (206, true, 711), (208, true, 1148), (209, true, 1148), (210, true, 1148), (211, true, 1148), (212, true, 1148), (213, true, 1106), (214, true, 42), (216, true, 1106), (217, false, 42), (219, false, 5308), (220, false, 13408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse17_subset r hr


end ProofLab.Erdos1011N41
