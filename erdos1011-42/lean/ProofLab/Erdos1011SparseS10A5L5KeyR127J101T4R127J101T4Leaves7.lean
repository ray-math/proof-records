import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse7

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse7)
    (cert := [(0, true, 924), (2, true, 224), (3, true, 1148), (7, true, 726), (9, true, 168), (10, true, 378), (13, true, 1106), (15, true, 938), (16, true, 728), (18, true, 316), (19, true, 42), (20, true, 42), (21, true, 14), (22, true, 28), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 42), (31, true, 42), (32, true, 42), (33, true, 42), (34, true, 42), (35, true, 1106), (37, true, 316), (38, true, 42), (39, true, 42), (40, true, 42), (41, true, 42), (42, true, 42), (43, true, 42), (44, true, 42), (45, true, 42), (46, true, 42), (47, true, 42), (48, true, 42), (49, true, 42), (50, true, 42), (51, true, 42), (52, true, 42), (53, true, 42), (54, true, 316), (56, true, 1106), (57, true, 42), (58, true, 42), (59, true, 42), (60, true, 42), (61, true, 711), (66, true, 711), (67, true, 42), (68, true, 711), (71, true, 42), (72, true, 790), (74, true, 632), (77, true, 42), (78, true, 42), (79, true, 42), (80, true, 42), (81, true, 42), (82, true, 1106), (83, true, 316), (85, true, 42), (86, true, 42), (87, true, 42), (88, true, 42), (90, true, 948), (92, true, 474), (93, true, 42), (95, true, 158), (96, true, 158), (97, true, 1106), (98, true, 42), (99, true, 1106), (100, true, 5308), (102, true, 13408), (104, true, 42), (105, true, 42), (106, true, 42), (107, true, 42), (108, true, 42), (111, true, 42), (112, true, 42), (113, true, 42), (114, true, 42), (115, true, 42), (116, true, 28), (117, true, 14), (119, true, 1422), (121, true, 42), (122, true, 42), (123, true, 42), (124, true, 42), (125, true, 711), (126, true, 474), (128, true, 237), (129, true, 42), (130, true, 711), (133, true, 42), (135, true, 1422), (136, true, 42), (137, true, 42), (138, true, 42), (139, true, 42), (140, true, 42), (141, true, 1422), (144, true, 42), (145, true, 42), (146, true, 42), (147, true, 42), (149, true, 1422), (151, true, 42), (153, true, 1422), (155, true, 42), (156, true, 711), (158, true, 711), (161, true, 42), (162, true, 711), (165, true, 42), (167, true, 1422), (168, true, 42), (169, true, 42), (170, true, 42), (171, true, 42), (172, true, 42), (175, true, 1422), (177, true, 42), (178, true, 42), (179, true, 42), (180, true, 42), (182, true, 1422), (184, true, 42), (186, true, 1422), (187, true, 42), (188, true, 395), (189, true, 395), (190, true, 380), (191, true, 437), (192, true, 200), (193, true, 326), (196, true, 1422), (197, true, 632), (198, true, 395), (199, true, 1106), (203, true, 42), (205, true, 437), (206, true, 437), (207, true, 437), (209, true, 822), (212, true, 1422), (213, true, 42), (215, true, 1422), (216, true, 42), (218, true, 316), (220, true, 1106), (221, true, 42), (224, true, 1422), (226, true, 42), (228, true, 1422), (232, true, 711), (234, true, 1148), (235, true, 1148), (236, true, 1148), (237, true, 1148), (238, true, 1148), (239, true, 1106), (240, true, 42), (242, true, 1106), (243, false, 42), (245, false, 5308), (246, false, 13408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse7)
    (cert := [(2, true, 14), (3, true, 10), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 4), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (18, true, 14), (36, true, 28), (54, true, 14), (56, true, 14), (61, true, 14), (62, true, 1), (63, true, 4), (64, true, 14), (66, true, 5), (68, true, 14), (70, true, 5), (75, true, 28), (82, true, 14), (83, true, 14), (90, true, 28), (96, true, 28), (99, true, 14), (100, true, 294), (103, true, 196), (118, true, 28), (125, true, 19), (128, true, 19), (130, true, 12), (131, true, 7), (132, true, 182), (134, true, 28), (141, true, 28), (148, true, 28), (152, true, 28), (156, true, 13), (157, true, 6), (158, true, 14), (160, true, 5), (162, true, 14), (163, true, 2), (164, true, 3), (166, true, 28), (175, true, 28), (181, true, 14), (183, true, 14), (185, true, 28), (192, true, 47), (196, true, 28), (201, true, 47), (204, true, 10), (208, true, 47), (210, true, 10), (211, true, 28), (214, true, 28), (217, true, 14), (218, true, 14), (224, true, 28), (227, true, 28), (230, true, 5), (232, true, 9), (234, true, 14), (235, true, 14), (238, true, 14), (239, true, 14), (242, true, 14), (244, false, 182), (245, false, 294), (246, true, 196)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse7)
    (cert := [(0, true, 7), (1, true, 7), (4, true, 2), (5, true, 2), (10, true, 5), (11, true, 5), (12, true, 2), (13, true, 5), (15, true, 7), (16, true, 2), (17, true, 5), (18, true, 1), (36, true, 1), (37, true, 7), (54, true, 7), (55, true, 1), (61, true, 4), (65, true, 3), (66, true, 1), (69, true, 3), (70, true, 1), (73, true, 3), (76, true, 5), (82, true, 1), (84, true, 7), (89, true, 7), (91, true, 1), (94, true, 2), (96, true, 6), (99, true, 7), (101, true, 7), (102, true, 46), (109, true, 64), (120, true, 8), (125, true, 4), (127, true, 2), (128, true, 2), (130, true, 4), (135, true, 8), (143, true, 8), (150, true, 8), (154, true, 8), (157, true, 4), (158, true, 4), (162, true, 4), (167, true, 8), (176, true, 8), (182, true, 8), (186, true, 8), (188, true, 3), (189, true, 7), (191, true, 2), (194, true, 7), (195, true, 1), (197, true, 7), (200, true, 3), (201, true, 1), (202, true, 1), (205, true, 7), (207, true, 3), (209, true, 2), (212, true, 8), (215, true, 8), (220, true, 8), (225, true, 8), (229, true, 8), (232, true, 4), (234, true, 7), (235, true, 7), (236, true, 5), (237, true, 7), (238, true, 7), (239, true, 7), (242, true, 7), (245, true, 7), (246, false, 46), (247, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse7)
    (cert := [(0, true, 154), (1, true, 154), (4, true, 110), (6, true, 154), (11, true, 154), (13, true, 44), (15, true, 154), (16, true, 154), (36, true, 70), (37, true, 42), (55, true, 112), (61, true, 99), (65, true, 99), (69, true, 55), (70, true, 44), (73, true, 70), (76, true, 42), (82, true, 28), (84, true, 84), (89, true, 112), (94, true, 28), (96, true, 84), (99, true, 154), (101, true, 154), (102, true, 1120), (110, true, 154), (119, true, 112), (125, true, 99), (127, true, 99), (130, true, 99), (135, true, 112), (142, true, 112), (149, true, 112), (153, true, 112), (157, true, 99), (158, true, 55), (159, true, 44), (162, true, 99), (167, true, 112), (173, true, 42), (174, true, 70), (182, true, 112), (186, true, 112), (188, true, 55), (189, true, 154), (191, true, 44), (194, true, 112), (197, true, 154), (199, true, 11), (200, true, 66), (201, true, 11), (202, true, 11), (204, true, 44), (205, true, 154), (207, true, 55), (209, true, 44), (210, true, 44), (212, true, 112), (215, true, 112), (217, true, 42), (219, true, 70), (222, true, 28), (223, true, 84), (228, true, 112), (231, true, 22), (232, true, 35), (233, true, 20), (234, true, 154), (235, true, 154), (236, true, 154), (238, true, 154), (239, true, 154), (242, true, 154), (245, true, 154), (246, false, 1120), (247, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

