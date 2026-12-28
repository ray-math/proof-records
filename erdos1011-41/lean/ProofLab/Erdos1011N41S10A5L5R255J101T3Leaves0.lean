import ProofLab.Erdos1011N41S10A5L5R255J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t3_sparse0)
    (cert := [(0, true, 3420), (2, true, 3560), (3, true, 860), (5, true, 4280), (9, true, 720), (11, true, 940), (12, true, 980), (13, true, 4100), (14, true, 1400), (16, true, 3160), (17, true, 3120), (18, true, 2880), (20, true, 10250), (21, true, 180), (22, true, 180), (23, true, 180), (24, true, 180), (25, true, 180), (26, true, 180), (27, true, 180), (28, true, 180), (29, true, 180), (30, true, 180), (31, true, 180), (32, true, 180), (33, true, 180), (34, true, 180), (35, true, 180), (36, true, 180), (37, true, 180), (38, true, 180), (39, true, 180), (40, true, 180), (41, true, 180), (42, true, 180), (43, true, 180), (44, true, 180), (45, true, 180), (46, true, 4100), (47, true, 2050), (48, true, 4100), (49, true, 4100), (50, true, 180), (51, true, 180), (52, true, 180), (53, true, 180), (54, true, 180), (55, true, 180), (56, true, 180), (57, true, 180), (58, true, 180), (59, true, 180), (60, true, 180), (61, true, 180), (62, true, 180), (63, true, 180), (64, true, 180), (65, true, 180), (66, true, 180), (67, true, 180), (68, true, 180), (69, true, 180), (70, true, 180), (71, true, 180), (72, true, 180), (73, true, 180), (74, true, 180), (75, true, 180), (76, true, 180), (77, true, 180), (78, true, 180), (79, true, 20), (80, true, 160), (81, true, 140), (82, true, 40), (83, true, 180), (84, true, 180), (85, true, 100), (86, true, 80), (87, true, 180), (88, true, 180), (89, true, 180), (90, true, 53300), (93, true, 180), (94, true, 180), (95, true, 180), (96, true, 180), (97, true, 180), (98, true, 180), (99, true, 180), (100, true, 180), (101, true, 180), (102, true, 180), (103, true, 180), (104, true, 180), (105, true, 14350), (107, true, 180), (108, true, 180), (109, true, 180), (110, true, 180), (111, true, 180), (112, true, 180), (113, true, 180), (114, true, 180), (115, true, 180), (116, true, 180), (117, true, 180), (118, true, 180), (119, true, 180), (120, true, 180), (121, true, 180), (122, true, 180), (123, true, 180), (124, true, 180), (125, true, 180), (126, true, 180), (127, true, 180), (128, true, 180), (129, true, 180), (130, true, 180), (131, true, 180), (132, true, 80), (133, true, 100), (134, true, 180), (135, true, 180), (136, true, 180), (137, true, 180), (138, true, 180), (139, true, 180), (140, true, 180), (141, true, 180), (142, true, 180), (143, true, 180), (144, true, 180), (145, true, 5017), (146, true, 5017), (147, true, 4316), (148, true, 7175), (149, true, 7175), (151, true, 180), (154, true, 5197), (155, true, 5197), (156, true, 3956), (157, true, 917), (158, true, 917), (159, true, 180), (160, true, 14350), (162, true, 180), (163, true, 180), (164, true, 180), (165, true, 180), (166, true, 180), (167, true, 14350), (169, true, 180), (170, true, 180), (171, true, 180), (172, true, 180), (173, true, 14350), (177, true, 180), (178, true, 2050), (179, true, 4100), (180, true, 4100), (181, true, 4100), (182, true, 180), (183, true, 7175), (184, true, 7175), (186, true, 180), (187, true, 180), (188, true, 180), (189, true, 3075), (190, true, 3075), (191, true, 180), (194, true, 180), (195, true, 180), (196, true, 180), (197, true, 180), (198, true, 180), (199, true, 40), (200, true, 140), (201, true, 180), (202, true, 180), (203, true, 180), (204, true, 180), (205, true, 180), (206, true, 180), (207, true, 180), (208, true, 180), (209, true, 7175), (210, true, 4280), (211, true, 4280), (212, true, 4280), (213, true, 4280), (214, true, 4280), (215, true, 4100), (216, true, 180), (217, false, 53300)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t3_sparse0)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 10), (4, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (10, true, 5), (14, true, 5), (15, true, 5), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 10), (20, true, 20), (46, true, 10), (47, true, 10), (49, true, 10), (91, true, 10), (92, true, 110), (106, true, 30), (145, true, 15), (146, true, 15), (148, true, 11), (149, true, 11), (150, true, 8), (152, true, 1), (153, true, 1), (154, true, 15), (155, true, 15), (157, true, 4), (158, true, 4), (161, true, 30), (168, true, 30), (174, true, 10), (175, true, 10), (176, true, 10), (179, true, 30), (183, true, 11), (184, true, 11), (185, true, 8), (192, true, 1), (193, true, 1), (209, true, 15), (210, true, 10), (211, true, 10), (215, true, 5), (217, true, 10), (218, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
