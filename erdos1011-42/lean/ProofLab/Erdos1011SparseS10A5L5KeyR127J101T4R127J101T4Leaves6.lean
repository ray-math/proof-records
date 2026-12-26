import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse6

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse6)
    (cert := [(1, true, 3), (2, true, 3), (4, true, 3), (6, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 1), (31, true, 3), (32, true, 1), (51, true, 1), (53, true, 3), (58, true, 2), (59, true, 2), (61, true, 2), (65, true, 2), (66, true, 2), (73, true, 3), (75, true, 1), (82, true, 3), (84, true, 1), (87, true, 2), (90, true, 2), (93, true, 37), (94, true, 11), (97, true, 3), (112, true, 4), (121, true, 2), (123, true, 1), (125, true, 1), (127, true, 2), (130, true, 4), (138, true, 4), (143, true, 4), (146, true, 2), (149, true, 2), (152, true, 1), (153, true, 1), (155, true, 2), (158, true, 1), (159, true, 1), (161, true, 4), (168, true, 4), (174, true, 4), (178, true, 4), (184, true, 3), (186, true, 1), (187, true, 2), (189, true, 4), (191, true, 1), (192, true, 3), (193, true, 2), (196, true, 3), (200, true, 3), (202, true, 4), (204, true, 4), (209, true, 4), (212, true, 4), (216, true, 3), (219, true, 1), (221, true, 2), (225, true, 3), (226, true, 3), (227, true, 3), (228, true, 3), (231, false, 37), (232, false, 11), (234, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse6)
    (cert := [(0, true, 322), (3, true, 270), (4, true, 126), (6, true, 448), (10, true, 126), (11, true, 154), (12, true, 434), (13, true, 308), (14, true, 280), (15, true, 124), (16, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 124), (33, true, 434), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 14), (38, true, 14), (39, true, 14), (40, true, 14), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 14), (50, true, 14), (51, true, 434), (52, true, 124), (54, true, 14), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 279), (59, true, 279), (60, true, 14), (61, true, 279), (62, true, 14), (63, true, 434), (64, true, 124), (67, true, 14), (68, true, 14), (69, true, 14), (70, true, 14), (71, true, 14), (74, true, 124), (76, true, 434), (77, true, 14), (78, true, 14), (79, true, 14), (81, true, 14), (83, true, 434), (84, true, 124), (85, true, 14), (86, true, 62), (88, true, 434), (89, true, 62), (92, true, 14), (93, true, 5416), (94, true, 1798), (96, true, 14), (99, true, 434), (100, true, 14), (101, true, 14), (103, true, 14), (104, true, 14), (105, true, 14), (106, true, 14), (107, true, 14), (108, true, 14), (109, true, 14), (110, true, 14), (111, true, 14), (112, true, 558), (114, true, 14), (116, true, 14), (117, true, 14), (119, true, 14), (120, true, 279), (124, true, 155), (125, true, 124), (126, true, 14), (128, true, 279), (129, true, 14), (130, true, 558), (132, true, 14), (134, true, 14), (135, true, 14), (136, true, 14), (137, true, 14), (138, true, 558), (139, true, 14), (140, true, 14), (141, true, 14), (142, true, 14), (143, true, 558), (145, true, 14), (146, true, 558), (150, true, 14), (152, true, 115), (153, true, 164), (156, true, 279), (157, true, 14), (159, true, 279), (160, true, 14), (161, true, 558), (162, true, 14), (164, true, 14), (165, true, 14), (166, true, 14), (167, true, 14), (168, true, 558), (169, true, 14), (170, true, 14), (171, true, 14), (173, true, 14), (174, true, 558), (176, true, 14), (178, true, 558), (182, true, 14), (184, true, 155), (185, true, 40), (186, true, 200), (188, true, 442), (189, true, 558), (190, true, 155), (191, true, 434), (193, true, 248), (194, true, 14), (196, true, 448), (197, true, 169), (198, true, 169), (199, true, 45), (200, true, 6), (202, true, 558), (203, true, 14), (204, true, 558), (207, true, 14), (209, true, 558), (210, true, 14), (212, true, 558), (214, true, 14), (215, true, 124), (219, true, 434), (221, true, 279), (223, true, 448), (224, true, 448), (225, true, 448), (226, true, 448), (227, true, 448), (228, true, 434), (229, true, 14), (231, false, 5416), (232, false, 1798), (233, true, 434)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse6)
    (cert := [(0, true, 966), (3, true, 726), (4, true, 182), (6, true, 1148), (10, true, 168), (11, true, 378), (12, true, 1106), (13, true, 938), (14, true, 728), (15, true, 316), (16, true, 42), (17, true, 42), (18, true, 42), (19, true, 42), (20, true, 42), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 42), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 42), (31, true, 158), (32, true, 158), (33, true, 1106), (34, true, 42), (35, true, 42), (36, true, 42), (37, true, 42), (38, true, 42), (39, true, 42), (40, true, 42), (41, true, 42), (42, true, 42), (43, true, 42), (44, true, 42), (45, true, 42), (46, true, 42), (47, true, 42), (48, true, 42), (49, true, 14), (50, true, 28), (51, true, 1106), (52, true, 316), (54, true, 42), (55, true, 42), (56, true, 42), (57, true, 42), (58, true, 711), (59, true, 711), (60, true, 42), (61, true, 711), (62, true, 42), (63, true, 1106), (64, true, 316), (67, true, 42), (68, true, 42), (69, true, 42), (70, true, 42), (71, true, 42), (74, true, 316), (76, true, 1106), (77, true, 42), (78, true, 42), (79, true, 42), (80, true, 42), (83, true, 1106), (84, true, 316), (85, true, 42), (88, true, 948), (89, true, 474), (92, true, 42), (93, true, 8152), (95, true, 1106), (96, true, 42), (98, true, 10564), (100, true, 42), (102, true, 42), (103, true, 42), (104, true, 42), (105, true, 42), (106, true, 42), (107, true, 42), (108, true, 42), (109, true, 42), (110, true, 42), (111, true, 42), (113, true, 1422), (115, true, 42), (116, true, 42), (117, true, 42), (118, true, 42), (120, true, 701), (122, true, 10), (124, true, 395), (125, true, 316), (126, true, 42), (128, true, 711), (129, true, 42), (131, true, 1422), (133, true, 42), (134, true, 42), (135, true, 42), (136, true, 42), (137, true, 42), (138, true, 1422), (139, true, 42), (140, true, 42), (141, true, 42), (142, true, 42), (144, true, 1422), (145, true, 42), (148, true, 1422), (151, true, 42), (152, true, 331), (153, true, 380), (156, true, 711), (157, true, 42), (159, true, 711), (160, true, 42), (161, true, 1422), (163, true, 42), (164, true, 42), (165, true, 42), (166, true, 42), (167, true, 42), (168, true, 1422), (169, true, 42), (170, true, 42), (171, true, 42), (172, true, 14), (173, true, 28), (175, true, 1422), (176, true, 42), (180, true, 1422), (183, true, 42), (184, true, 405), (185, true, 64), (186, true, 516), (188, true, 1148), (189, true, 1422), (190, true, 395), (191, true, 1106), (193, true, 632), (194, true, 42), (196, true, 1148), (197, true, 437), (198, true, 437), (199, true, 111), (202, true, 1422), (203, true, 42), (206, true, 1422), (208, true, 42), (209, true, 1422), (210, true, 42), (211, true, 316), (213, true, 1106), (214, true, 42), (216, true, 1422), (221, true, 711), (223, true, 1148), (224, true, 1148), (225, true, 1148), (226, true, 1148), (227, true, 1148), (228, true, 1106), (229, true, 42), (231, false, 8152), (232, true, 1106), (233, false, 10564)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse6)
    (cert := [(0, true, 154), (3, true, 154), (5, true, 154), (6, true, 154), (7, true, 132), (8, true, 154), (9, true, 154), (12, true, 22), (13, true, 154), (14, true, 154), (33, true, 126), (51, true, 126), (58, true, 88), (59, true, 88), (61, true, 88), (63, true, 126), (72, true, 28), (73, true, 28), (76, true, 70), (83, true, 126), (86, true, 28), (88, true, 28), (91, true, 70), (93, true, 1414), (95, true, 154), (99, true, 154), (112, true, 126), (120, true, 66), (122, true, 22), (125, true, 88), (127, true, 44), (128, true, 44), (130, true, 126), (138, true, 126), (143, true, 126), (147, true, 126), (152, true, 66), (154, true, 22), (155, true, 88), (159, true, 88), (161, true, 126), (168, true, 126), (174, true, 126), (177, true, 28), (179, true, 28), (181, true, 70), (184, true, 88), (186, true, 22), (188, true, 132), (189, true, 126), (190, true, 66), (191, true, 44), (193, true, 132), (195, true, 22), (196, true, 154), (197, true, 66), (198, true, 22), (201, true, 22), (202, true, 126), (205, true, 126), (209, true, 126), (211, true, 126), (217, true, 28), (218, true, 14), (219, true, 84), (220, true, 11), (221, true, 49), (222, true, 17), (223, true, 154), (224, true, 154), (227, true, 154), (228, true, 154), (231, false, 1414), (232, true, 154), (233, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

