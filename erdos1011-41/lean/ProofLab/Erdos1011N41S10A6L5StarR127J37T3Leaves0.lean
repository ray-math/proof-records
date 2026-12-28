import ProofLab.Erdos1011N41S10A6L5StarR127J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 3 ++ [⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 3 ++ [⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t3_sparse0)
    (cert := [(0, true, 84), (1, true, 69), (2, true, 33), (4, true, 459), (5, true, 36), (7, true, 48), (8, true, 33), (9, true, 78), (10, true, 18), (11, true, 81), (12, true, 99), (13, true, 912), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 3), (58, true, 3), (59, true, 3), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 3), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, true, 3), (94, true, 3), (95, true, 3), (96, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 3), (106, true, 3), (107, true, 3), (108, true, 3), (109, true, 3), (110, true, 3), (111, true, 342), (114, true, 3), (115, true, 3), (116, true, 3), (117, true, 3), (118, true, 3), (119, true, 3), (120, true, 3), (121, true, 3), (122, true, 3), (123, true, 3), (124, true, 3), (125, true, 3), (126, true, 3), (127, true, 3), (128, true, 3), (129, true, 3), (130, true, 3), (131, true, 3), (132, true, 3), (133, true, 3), (134, true, 3), (135, true, 3), (136, true, 3), (137, true, 3), (138, true, 3), (139, true, 3), (140, true, 3), (141, true, 3), (142, true, 3), (143, true, 3), (144, true, 3), (145, true, 3), (146, true, 3), (147, true, 3), (148, true, 3), (149, true, 3), (150, true, 3), (151, true, 3), (152, true, 3), (153, true, 3), (154, true, 3), (155, true, 3), (156, true, 3), (157, true, 456), (158, true, 114), (159, true, 456), (162, true, 456), (163, true, 114), (164, true, 456), (166, true, 3), (167, true, 191), (168, true, 191), (169, true, 191), (170, true, 191), (171, true, 71), (172, true, 191), (175, true, 3), (178, true, 114), (179, true, 114), (180, true, 114), (181, true, 114), (182, true, 114), (183, true, 114), (184, true, 114), (185, true, 114), (186, true, 114), (187, true, 3), (188, true, 3), (189, true, 3), (190, true, 3), (191, true, 188), (192, true, 188), (193, true, 188), (194, true, 462), (195, true, 3), (196, true, 3), (197, true, 3), (198, true, 3), (199, true, 74), (200, true, 74), (201, true, 3), (202, true, 3), (203, true, 3), (204, true, 3), (205, true, 3), (206, true, 3), (207, true, 3), (209, true, 513), (210, true, 117), (211, true, 117), (212, true, 114), (213, true, 3), (214, false, 342)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 3 ++ [⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 37 3 ++ [⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J37t3_sparse0)
    (cert := [(1, true, 5), (2, true, 10), (3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (10, true, 5), (11, true, 10), (12, true, 5), (13, true, 20), (14, true, 10), (66, true, 4), (67, true, 8), (112, true, 10), (113, true, 10), (157, true, 10), (158, true, 10), (159, true, 10), (160, true, 2), (161, true, 10), (162, true, 10), (163, true, 10), (165, true, 10), (167, true, 10), (168, true, 10), (169, true, 10), (173, true, 4), (174, true, 8), (176, true, 10), (177, true, 2), (179, true, 10), (181, true, 2), (182, true, 10), (183, true, 10), (186, true, 10), (191, true, 10), (192, true, 10), (193, true, 10), (208, true, 12), (209, true, 3), (210, true, 10), (212, true, 5), (214, true, 20), (215, false, 12), (216, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
