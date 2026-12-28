import ProofLab.Erdos1011N41S10A5L5R253J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 6 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 6 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t6_sparse0)
    (cert := [(3, true, 4), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (13, true, 4), (14, true, 8), (36, true, 1), (38, true, 1), (45, true, 4), (46, true, 4), (47, true, 4), (52, true, 1), (86, true, 44), (89, true, 1), (90, true, 1), (97, true, 12), (104, true, 1), (143, true, 1), (145, true, 3), (147, true, 1), (148, true, 4), (149, true, 3), (150, true, 2), (151, true, 1), (153, true, 4), (154, true, 4), (155, true, 2), (156, true, 3), (157, true, 12), (163, true, 12), (169, true, 12), (172, true, 4), (173, true, 4), (174, true, 4), (175, true, 4), (176, true, 4), (177, true, 4), (180, true, 1), (182, true, 2), (183, true, 3), (184, true, 4), (185, true, 4), (203, true, 1), (204, true, 5), (206, true, 4), (207, true, 4), (209, true, 4), (210, true, 4), (212, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 6 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 6 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t6_sparse0)
    (cert := [(0, true, 1600), (1, true, 612), (2, true, 1086), (5, true, 936), (6, true, 1548), (8, true, 1104), (9, true, 1340), (10, true, 1288), (11, true, 496), (12, true, 208), (13, true, 260), (14, true, 258), (15, true, 52), (16, true, 52), (17, true, 52), (18, true, 52), (19, true, 52), (20, true, 52), (21, true, 52), (22, true, 52), (23, true, 52), (24, true, 52), (25, true, 52), (26, true, 52), (27, true, 52), (28, true, 52), (29, true, 52), (30, true, 52), (31, true, 12), (32, true, 40), (33, true, 52), (34, true, 52), (35, true, 52), (37, true, 903), (38, true, 903), (39, true, 52), (40, true, 52), (41, true, 52), (42, true, 52), (43, true, 52), (44, true, 52), (45, true, 1548), (47, true, 258), (48, true, 52), (49, true, 52), (50, true, 52), (51, true, 52), (53, true, 903), (54, true, 52), (55, true, 52), (56, true, 52), (57, true, 52), (58, true, 52), (59, true, 52), (60, true, 52), (61, true, 52), (62, true, 52), (63, true, 52), (64, true, 52), (65, true, 52), (66, true, 52), (67, true, 52), (68, true, 52), (69, true, 52), (70, true, 52), (71, true, 52), (72, true, 52), (73, true, 52), (74, true, 52), (75, true, 52), (76, true, 52), (77, true, 52), (78, true, 52), (79, true, 52), (80, true, 52), (81, true, 52), (82, true, 52), (83, true, 52), (84, true, 52), (85, true, 52), (87, true, 1548), (88, true, 52), (89, true, 903), (90, true, 903), (91, true, 52), (92, true, 52), (93, true, 52), (94, true, 52), (95, true, 52), (96, true, 52), (98, true, 1290), (99, true, 516), (100, true, 52), (101, true, 52), (102, true, 52), (103, true, 52), (104, true, 462), (105, true, 54), (106, true, 387), (107, true, 52), (108, true, 52), (109, true, 52), (110, true, 52), (111, true, 52), (112, true, 22), (113, true, 30), (114, true, 42), (115, true, 10), (116, true, 52), (117, true, 52), (118, true, 52), (119, true, 52), (120, true, 52), (121, true, 52), (122, true, 52), (123, true, 52), (124, true, 52), (125, true, 52), (126, true, 52), (127, true, 52), (128, true, 24), (129, true, 28), (130, true, 52), (131, true, 52), (132, true, 52), (133, true, 52), (134, true, 52), (135, true, 52), (136, true, 52), (137, true, 52), (138, true, 52), (139, true, 52), (140, true, 52), (141, true, 52), (142, true, 206), (143, true, 697), (144, true, 52), (146, true, 79), (147, true, 1546), (148, true, 645), (149, true, 439), (151, true, 697), (152, true, 206), (153, true, 1600), (154, true, 618), (156, true, 491), (158, true, 258), (159, true, 1548), (160, true, 52), (161, true, 52), (162, true, 52), (164, true, 1548), (165, true, 258), (166, true, 52), (167, true, 52), (168, true, 52), (170, true, 774), (171, true, 1032), (172, true, 1090), (173, true, 716), (176, true, 1548), (178, true, 258), (179, true, 52), (180, true, 903), (181, true, 52), (184, true, 1548), (185, true, 1161), (186, true, 52), (187, true, 52), (188, true, 52), (189, true, 52), (190, true, 52), (191, true, 52), (192, true, 52), (193, true, 52), (194, true, 52), (195, true, 52), (196, true, 52), (197, true, 52), (198, true, 52), (199, true, 52), (200, true, 52), (201, true, 52), (202, true, 52), (203, true, 903), (205, true, 1600), (206, true, 1600), (207, true, 1600), (208, true, 1600), (209, true, 1600), (210, true, 1548), (211, true, 52), (212, true, 1548)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
