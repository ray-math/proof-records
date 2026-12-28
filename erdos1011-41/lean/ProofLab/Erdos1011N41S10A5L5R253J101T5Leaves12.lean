import ProofLab.Erdos1011N41S10A5L5R253J101T5Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse12)
    (cert := [(0, true, 170), (1, true, 45), (2, true, 65), (3, true, 30), (4, true, 120), (5, true, 170), (6, true, 165), (7, true, 135), (8, true, 80), (10, true, 130), (11, true, 100), (12, true, 5), (15, true, 35), (16, true, 65), (18, true, 5), (19, true, 5), (20, true, 5), (22, true, 54), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (42, true, 85), (43, true, 85), (44, true, 2), (45, true, 52), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 54), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 54), (57, true, 54), (59, true, 54), (60, true, 113), (62, true, 111), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (68, true, 85), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 5), (92, true, 5), (93, true, 5), (94, true, 5), (95, true, 5), (96, true, 5), (97, true, 5), (98, true, 5), (99, true, 5), (100, true, 5), (101, true, 165), (102, true, 1380), (104, true, 5), (106, true, 85), (107, true, 85), (109, true, 54), (111, true, 5), (112, true, 5), (113, true, 5), (114, true, 54), (116, true, 5), (117, true, 5), (118, true, 5), (120, true, 54), (122, true, 54), (124, true, 54), (126, true, 224), (128, true, 5), (129, true, 5), (130, true, 5), (131, true, 5), (132, true, 85), (134, true, 5), (135, true, 5), (136, true, 5), (137, true, 5), (138, true, 5), (139, true, 5), (140, true, 5), (141, true, 5), (142, true, 5), (143, true, 5), (144, true, 5), (145, true, 5), (146, true, 5), (147, true, 5), (148, true, 5), (149, true, 5), (150, true, 5), (151, true, 5), (152, true, 5), (153, true, 5), (154, true, 5), (155, true, 5), (156, true, 5), (157, true, 5), (158, true, 5), (159, true, 5), (160, true, 5), (161, true, 5), (162, true, 5), (163, true, 5), (164, true, 5), (165, true, 5), (167, true, 54), (168, true, 80), (169, true, 5), (170, true, 5), (171, true, 90), (174, true, 165), (175, true, 85), (176, true, 170), (177, true, 85), (178, true, 54), (179, true, 54), (180, true, 54), (182, true, 224), (184, true, 5), (185, true, 5), (186, true, 5), (187, true, 54), (189, true, 54), (191, true, 54), (194, true, 224), (196, true, 5), (197, true, 5), (198, true, 5), (200, true, 54), (201, true, 1), (202, true, 111), (203, true, 1), (204, true, 111), (205, true, 165), (206, true, 3), (207, true, 56), (208, true, 224), (210, true, 5), (211, true, 85), (213, true, 5), (214, true, 15), (215, true, 80), (217, true, 80), (218, true, 80), (219, true, 5), (220, true, 5), (221, true, 5), (222, true, 5), (223, true, 5), (224, true, 5), (225, true, 5), (226, true, 5), (227, true, 5), (228, true, 5), (229, true, 5), (230, true, 5), (231, true, 5), (232, true, 5), (233, true, 5), (234, true, 5), (235, true, 5), (236, true, 54), (237, true, 31), (238, true, 170), (239, true, 170), (240, true, 170), (241, true, 170), (242, true, 116), (243, true, 165), (244, true, 5), (246, true, 165), (247, false, 1380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t5_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 5 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t5_sparse12)
    (cert := [(0, true, 14), (1, true, 20), (2, true, 20), (6, true, 20), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 15), (12, true, 5), (13, true, 10), (14, true, 5), (15, true, 10), (16, true, 5), (17, true, 10), (21, true, 6), (41, true, 10), (43, true, 10), (45, true, 6), (50, true, 6), (55, true, 6), (56, true, 6), (58, true, 4), (59, true, 2), (61, true, 12), (62, true, 14), (67, true, 10), (101, true, 20), (103, true, 20), (105, true, 10), (107, true, 10), (108, true, 150), (110, true, 6), (115, true, 6), (119, true, 6), (121, true, 2), (123, true, 4), (125, true, 6), (127, true, 26), (133, true, 10), (166, true, 6), (169, true, 10), (172, true, 20), (173, true, 10), (175, true, 10), (176, true, 20), (177, true, 10), (178, true, 6), (179, true, 6), (181, true, 6), (183, true, 26), (188, true, 6), (189, true, 6), (190, true, 4), (192, true, 2), (193, true, 20), (195, true, 6), (199, true, 6), (203, true, 26), (205, true, 12), (206, true, 14), (209, true, 26), (212, true, 10), (216, true, 10), (217, true, 20), (236, true, 6), (237, true, 4), (238, true, 20), (239, true, 20), (240, true, 20), (241, true, 10), (242, true, 20), (243, true, 20), (246, true, 20), (247, true, 20), (248, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t5_sparse12_subset r hr


end ProofLab.Erdos1011N41
