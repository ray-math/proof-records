import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t6_sparse4)
    (cert := [(0, true, 1232), (2, true, 1232), (4, true, 392), (6, true, 1176), (7, true, 784), (8, true, 238), (9, true, 162), (10, true, 1176), (12, true, 42), (13, true, 56), (14, true, 42), (15, true, 14), (16, true, 42), (17, true, 42), (18, true, 42), (19, true, 42), (20, true, 56), (21, true, 56), (22, true, 56), (23, true, 56), (24, true, 56), (25, true, 56), (26, true, 56), (27, true, 14), (28, true, 14), (29, true, 56), (30, true, 14), (31, true, 14), (32, true, 56), (33, true, 56), (34, true, 56), (35, true, 56), (36, true, 56), (37, true, 56), (38, true, 56), (39, true, 56), (40, true, 56), (41, true, 56), (42, true, 56), (43, true, 14), (44, true, 14), (45, true, 56), (46, true, 14), (47, true, 14), (48, true, 56), (49, true, 56), (50, true, 56), (51, true, 56), (52, true, 56), (53, true, 669), (54, true, 507), (55, true, 162), (56, true, 56), (57, true, 669), (58, true, 56), (59, true, 56), (60, true, 56), (61, true, 56), (62, true, 56), (63, true, 14), (64, true, 14), (65, true, 28), (66, true, 28), (67, true, 14), (68, true, 14), (69, true, 56), (71, true, 1014), (72, true, 324), (73, true, 56), (74, true, 56), (75, true, 56), (76, true, 56), (77, true, 56), (78, true, 56), (79, true, 56), (80, true, 56), (81, true, 56), (82, true, 56), (83, true, 14), (87, true, 56), (88, true, 14), (89, true, 980), (90, true, 1174), (91, true, 14), (92, true, 56), (93, true, 56), (94, true, 56), (95, true, 56), (96, true, 42), (97, true, 14), (99, true, 669), (100, true, 669), (102, true, 56), (103, true, 669), (106, true, 56), (107, true, 56), (108, true, 56), (109, true, 56), (110, true, 56), (111, true, 1218), (112, true, 1218), (113, true, 1232), (114, true, 14), (115, true, 14), (116, true, 56), (117, true, 14), (118, true, 14), (119, true, 56), (120, true, 1176), (121, true, 162), (122, true, 56), (123, true, 56), (124, true, 56), (125, true, 56), (126, true, 183), (128, true, 486), (129, true, 669), (130, true, 56), (131, true, 563), (133, true, 106), (134, true, 56), (135, true, 56), (136, true, 56), (137, true, 56), (138, true, 56), (139, true, 14), (140, true, 14), (141, true, 56), (142, true, 14), (143, true, 14), (144, true, 56), (146, true, 1176), (147, true, 162), (148, true, 56), (149, true, 56), (150, true, 56), (151, true, 56), (152, true, 1176), (153, true, 324), (154, true, 507), (156, true, 507), (157, true, 1176), (159, true, 324), (160, true, 56), (162, true, 563), (164, true, 58), (165, true, 1070), (166, true, 316), (168, true, 56), (169, true, 162), (170, true, 1176), (172, true, 56), (173, true, 56), (174, true, 56), (175, true, 56), (176, true, 14), (177, true, 162), (178, true, 1176), (180, true, 14), (181, true, 56), (182, true, 14), (183, true, 14), (184, true, 1014), (185, true, 324), (186, true, 56), (187, true, 366), (188, true, 972), (189, true, 56), (191, true, 669), (192, true, 1232), (193, true, 1190), (194, true, 1232), (195, true, 1190), (196, true, 1190), (197, true, 1176), (198, true, 14), (199, true, 42), (200, false, 14), (201, true, 2154), (202, true, 3668)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t6_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t6_sparse4)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (10, true, 8), (11, true, 8), (53, true, 5), (54, true, 3), (55, true, 2), (57, true, 5), (70, true, 8), (84, true, 8), (85, true, 8), (86, true, 8), (98, true, 1), (99, true, 4), (101, true, 5), (104, true, 2), (105, true, 3), (120, true, 8), (126, true, 3), (127, true, 2), (129, true, 5), (132, true, 5), (145, true, 8), (152, true, 5), (155, true, 8), (156, true, 8), (158, true, 5), (161, true, 2), (162, true, 8), (163, true, 3), (164, true, 1), (165, true, 1), (167, true, 2), (171, true, 8), (179, true, 8), (184, true, 8), (187, true, 8), (190, true, 1), (191, true, 3), (192, true, 8), (193, true, 8), (195, true, 8), (196, true, 8), (197, true, 8), (200, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t6_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

