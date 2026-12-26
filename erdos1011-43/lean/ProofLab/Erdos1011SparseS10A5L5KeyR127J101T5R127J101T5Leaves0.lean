import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T5R127J101T5Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse0)
    (cert := [(0, true, 69), (2, true, 18), (3, true, 27), (5, true, 96), (10, true, 27), (11, true, 33), (13, true, 93), (15, true, 66), (16, true, 60), (17, true, 31), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 31), (34, true, 93), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 93), (52, true, 31), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 3), (59, true, 62), (60, true, 62), (61, true, 3), (62, true, 62), (63, true, 3), (64, true, 93), (65, true, 31), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (75, true, 31), (77, true, 93), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 93), (83, true, 31), (84, true, 3), (87, true, 93), (88, true, 31), (90, true, 3), (91, true, 1041), (93, true, 465), (95, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 3), (106, true, 3), (107, true, 3), (109, true, 124), (111, true, 3), (112, true, 3), (113, true, 3), (114, true, 3), (115, true, 49), (116, true, 13), (119, true, 31), (120, true, 31), (121, true, 3), (123, true, 62), (124, true, 3), (125, true, 124), (128, true, 3), (129, true, 3), (130, true, 3), (131, true, 3), (132, true, 3), (134, true, 124), (137, true, 3), (138, true, 3), (139, true, 3), (140, true, 3), (142, true, 124), (145, true, 3), (146, true, 124), (149, true, 3), (151, true, 62), (154, true, 62), (156, true, 3), (158, true, 62), (159, true, 3), (160, true, 124), (163, true, 3), (164, true, 3), (165, true, 3), (166, true, 3), (167, true, 3), (168, true, 124), (171, true, 3), (172, true, 3), (173, true, 3), (174, true, 3), (175, true, 124), (178, true, 3), (179, true, 62), (181, true, 62), (183, true, 3), (184, true, 44), (185, true, 31), (186, true, 34), (188, true, 77), (190, true, 124), (192, true, 31), (193, true, 93), (195, true, 62), (196, true, 3), (199, true, 96), (200, true, 34), (201, true, 34), (202, true, 3), (203, true, 19), (205, true, 124), (208, true, 3), (209, true, 124), (212, true, 3), (214, true, 124), (218, true, 3), (221, true, 124), (224, true, 3), (225, true, 31), (226, true, 93), (228, true, 62), (230, true, 96), (231, true, 96), (232, true, 96), (233, true, 96), (234, true, 96), (235, true, 93), (236, true, 3), (239, false, 1041), (240, false, 465)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse0)
    (cert := [(0, true, 308), (2, true, 308), (4, true, 308), (5, true, 308), (6, true, 264), (7, true, 308), (8, true, 308), (13, true, 44), (15, true, 308), (16, true, 308), (34, true, 280), (51, true, 280), (59, true, 176), (60, true, 176), (62, true, 176), (64, true, 280), (73, true, 28), (74, true, 28), (77, true, 224), (82, true, 280), (85, true, 84), (87, true, 112), (89, true, 84), (91, true, 3108), (94, true, 308), (108, true, 280), (115, true, 132), (117, true, 44), (120, true, 176), (122, true, 88), (123, true, 88), (125, true, 280), (134, true, 280), (142, true, 280), (147, true, 196), (148, true, 84), (150, true, 132), (152, true, 44), (153, true, 176), (158, true, 176), (160, true, 280), (168, true, 280), (175, true, 280), (180, true, 252), (182, true, 28), (184, true, 176), (186, true, 44), (188, true, 264), (190, true, 280), (192, true, 132), (193, true, 88), (195, true, 264), (197, true, 44), (199, true, 308), (200, true, 132), (201, true, 44), (204, true, 44), (205, true, 280), (210, true, 56), (211, true, 224), (214, true, 280), (219, true, 224), (220, true, 28), (222, true, 28), (226, true, 280), (227, true, 22), (228, true, 129), (229, true, 3), (230, true, 308), (231, true, 308), (234, true, 308), (235, true, 308), (239, false, 3108), (240, true, 308)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse0)
    (cert := [(3, true, 308), (5, true, 308), (6, true, 264), (7, true, 308), (8, true, 308), (9, true, 308), (13, true, 44), (14, true, 308), (15, true, 308), (16, true, 308), (34, true, 280), (51, true, 280), (59, true, 176), (60, true, 176), (62, true, 176), (65, true, 224), (66, true, 28), (67, true, 28), (74, true, 28), (75, true, 84), (76, true, 28), (77, true, 140), (82, true, 280), (87, true, 280), (92, true, 308), (93, true, 3108), (109, true, 280), (115, true, 132), (117, true, 44), (120, true, 176), (122, true, 88), (123, true, 88), (126, true, 280), (135, true, 280), (141, true, 196), (143, true, 56), (144, true, 28), (146, true, 280), (150, true, 132), (152, true, 44), (153, true, 176), (158, true, 176), (161, true, 280), (169, true, 280), (176, true, 252), (177, true, 28), (179, true, 280), (184, true, 176), (186, true, 44), (188, true, 264), (191, true, 280), (192, true, 132), (193, true, 88), (195, true, 264), (197, true, 44), (199, true, 308), (200, true, 132), (201, true, 44), (204, true, 44), (206, true, 280), (209, true, 280), (213, true, 112), (216, true, 168), (221, true, 280), (226, true, 280), (227, true, 22), (228, true, 129), (229, true, 3), (230, true, 308), (231, true, 308), (234, true, 308), (235, true, 308), (239, true, 308), (240, false, 3108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse0)
    (cert := [(1, true, 154), (3, true, 154), (5, true, 154), (6, true, 110), (12, true, 154), (13, true, 44), (15, true, 154), (16, true, 154), (33, true, 126), (51, true, 98), (53, true, 28), (58, true, 44), (59, true, 55), (60, true, 99), (62, true, 99), (66, true, 98), (67, true, 28), (73, true, 84), (74, true, 28), (76, true, 14), (83, true, 126), (85, true, 28), (86, true, 42), (87, true, 56), (92, true, 154), (94, true, 154), (96, true, 1260), (110, true, 126), (115, true, 99), (118, true, 55), (120, true, 44), (122, true, 99), (127, true, 126), (133, true, 70), (136, true, 56), (143, true, 126), (148, true, 126), (150, true, 99), (153, true, 33), (155, true, 66), (157, true, 55), (158, true, 44), (162, true, 126), (170, true, 126), (176, true, 126), (181, true, 126), (184, true, 11), (186, true, 132), (187, true, 110), (189, true, 126), (193, true, 121), (194, true, 110), (195, true, 22), (198, true, 44), (199, true, 154), (201, true, 11), (203, true, 88), (204, true, 44), (207, true, 126), (211, true, 126), (215, true, 98), (217, true, 28), (223, true, 126), (225, true, 126), (227, true, 22), (228, true, 52), (229, true, 3), (230, true, 154), (232, true, 154), (233, true, 154), (234, true, 154), (235, true, 154), (239, true, 154), (240, true, 154), (241, false, 1260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

