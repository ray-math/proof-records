import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse2)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (7, true, 18), (8, true, 18), (10, true, 18), (12, true, 4), (17, true, 18), (18, true, 18), (57, true, 4), (58, true, 7), (61, true, 11), (63, true, 11), (87, true, 10), (88, true, 12), (95, true, 64), (108, true, 18), (109, true, 18), (111, true, 82), (112, true, 18), (113, true, 18), (124, true, 11), (126, true, 11), (128, true, 7), (129, true, 4), (148, true, 22), (153, true, 11), (156, true, 11), (158, true, 11), (176, true, 22), (181, true, 3), (183, true, 18), (185, true, 6), (186, true, 6), (188, true, 7), (189, true, 18), (191, true, 8), (195, true, 7), (196, true, 18), (197, true, 7), (199, true, 1), (203, true, 18), (204, true, 4), (214, true, 18), (215, true, 4), (222, true, 18), (225, true, 2), (226, true, 2), (230, true, 6), (231, true, 16), (234, true, 11), (236, true, 18), (237, true, 82), (238, true, 18), (239, true, 18), (242, false, 64), (247, true, 36), (248, true, 36), (249, true, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse2)
    (cert := [(95, true, 1), (106, true, 1), (107, true, 1), (237, true, 1), (242, false, 1), (246, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse2)
    (cert := [(0, true, 28782), (3, true, 28782), (5, true, 27612), (7, true, 8190), (8, true, 27612), (9, true, 27612), (11, true, 19422), (12, true, 650), (13, true, 27612), (15, true, 19216), (16, true, 8396), (19, true, 1170), (20, true, 1170), (21, true, 1170), (22, true, 1170), (23, true, 1170), (24, true, 1170), (25, true, 1170), (26, true, 1170), (27, true, 1170), (28, true, 1170), (29, true, 1170), (30, true, 1170), (31, true, 1170), (32, true, 1170), (33, true, 1170), (34, true, 8396), (35, true, 1170), (36, true, 1170), (37, true, 1170), (38, true, 1170), (39, true, 1170), (40, true, 1170), (41, true, 1170), (42, true, 1170), (43, true, 1170), (44, true, 1170), (45, true, 1170), (46, true, 1170), (47, true, 1170), (48, true, 1170), (49, true, 1170), (50, true, 1170), (51, true, 8396), (52, true, 1170), (53, true, 1170), (54, true, 1170), (55, true, 702), (56, true, 468), (57, true, 14131), (60, true, 14131), (62, true, 1170), (64, true, 14131), (65, true, 1170), (66, true, 8396), (67, true, 1170), (68, true, 1170), (69, true, 1170), (70, true, 1170), (71, true, 1170), (72, true, 1774), (73, true, 6622), (75, true, 1170), (76, true, 1170), (77, true, 1170), (78, true, 1170), (81, true, 8396), (82, true, 1170), (83, true, 8396), (84, true, 21640), (86, true, 12594), (87, true, 2424), (89, true, 1170), (90, true, 1170), (91, true, 1170), (92, true, 1170), (93, true, 1170), (94, true, 1170), (95, true, 294862), (99, true, 702), (100, true, 468), (101, true, 1170), (102, true, 27612), (103, true, 28782), (104, true, 322474), (105, true, 1170), (110, true, 1170), (112, true, 1170), (114, true, 1170), (115, true, 1170), (116, true, 1170), (117, true, 1170), (118, true, 8396), (119, true, 1170), (120, true, 1170), (121, true, 1170), (122, true, 468), (123, true, 702), (125, true, 14131), (126, true, 14131), (127, true, 1170), (129, true, 14131), (130, true, 1170), (131, true, 8396), (132, true, 1170), (133, true, 1170), (134, true, 936), (135, true, 234), (136, true, 1170), (137, true, 1170), (138, true, 8396), (139, true, 1170), (140, true, 1170), (141, true, 1170), (142, true, 1170), (143, true, 5972), (144, true, 2424), (145, true, 1170), (146, true, 8396), (147, true, 36658), (149, true, 1170), (150, true, 1170), (151, true, 1170), (152, true, 1170), (154, true, 14131), (155, true, 13481), (156, true, 650), (157, true, 1170), (158, true, 14131), (159, true, 1170), (160, true, 8396), (161, true, 1170), (162, true, 1170), (163, true, 1170), (164, true, 1170), (165, true, 1170), (166, true, 8396), (167, true, 1170), (168, true, 1170), (169, true, 1170), (170, true, 1170), (171, true, 8396), (173, true, 1170), (174, true, 8396), (175, true, 36658), (177, true, 1170), (178, true, 1170), (179, true, 1170), (180, true, 1170), (181, true, 13481), (182, true, 27612), (184, true, 1300), (187, true, 8396), (188, true, 13481), (190, true, 27482), (192, true, 1430), (193, true, 1170), (194, true, 28782), (195, true, 520), (198, true, 520), (199, true, 12571), (200, true, 8396), (201, true, 1170), (202, true, 8396), (205, true, 36658), (206, true, 1170), (207, true, 1170), (208, true, 1170), (209, true, 1170), (210, true, 8396), (212, true, 1170), (213, true, 8396), (216, true, 36658), (217, true, 1170), (218, true, 1170), (219, true, 1170), (220, true, 1170), (221, true, 8396), (223, true, 25838), (227, true, 10820), (228, true, 1170), (229, true, 36658), (232, true, 1170), (233, true, 8396), (234, true, 5735), (235, true, 28782), (236, true, 28782), (237, true, 323644), (238, true, 28782), (239, true, 28782), (240, true, 27612), (241, true, 1170), (242, false, 294862), (244, false, 1170), (245, true, 378868)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse2)
    (cert := [(0, true, 117), (2, true, 117), (3, true, 117), (4, true, 117), (5, true, 117), (6, true, 117), (8, true, 117), (11, true, 117), (12, true, 13), (13, true, 68), (14, true, 49), (15, true, 117), (34, true, 34), (51, true, 34), (59, true, 65), (60, true, 52), (61, true, 13), (63, true, 13), (64, true, 52), (66, true, 34), (72, true, 19), (74, true, 15), (79, true, 2), (80, true, 32), (83, true, 34), (85, true, 66), (86, true, 83), (87, true, 15), (95, true, 1160), (96, true, 117), (97, true, 117), (98, true, 1277), (118, true, 34), (125, true, 65), (126, true, 65), (128, true, 65), (131, true, 34), (138, true, 34), (143, true, 34), (146, true, 34), (147, true, 164), (153, true, 65), (155, true, 65), (158, true, 65), (160, true, 34), (166, true, 34), (172, true, 34), (174, true, 34), (175, true, 164), (181, true, 117), (182, true, 52), (184, true, 26), (187, true, 34), (188, true, 52), (191, true, 26), (192, true, 117), (194, true, 39), (196, true, 117), (197, true, 13), (198, true, 26), (200, true, 34), (202, true, 34), (205, true, 164), (211, true, 34), (213, true, 34), (216, true, 164), (221, true, 34), (222, true, 81), (224, true, 83), (229, true, 164), (233, true, 34), (234, true, 31), (235, true, 117), (236, true, 117), (237, true, 1277), (239, true, 117), (242, false, 1160), (244, true, 1511)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

