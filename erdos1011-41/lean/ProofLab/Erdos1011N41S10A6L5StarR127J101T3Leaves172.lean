import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse172

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf344 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse172)
    (cert := [(0, true, 2672), (4, true, 252), (5, true, 70), (6, true, 30), (7, true, 242), (9, true, 172), (12, true, 242), (13, true, 242), (14, true, 252), (15, true, 242), (19, true, 2), (20, true, 8), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 242), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 242), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 8), (57, true, 2), (59, true, 121), (61, true, 121), (62, true, 10), (63, true, 121), (65, true, 10), (66, true, 242), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 242), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 242), (78, true, 10), (79, true, 242), (82, true, 484), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 2662), (90, true, 8026), (91, true, 2420), (96, true, 10), (97, true, 10), (99, true, 242), (100, true, 252), (101, true, 10), (103, true, 10), (104, true, 10), (105, true, 10), (106, true, 10), (107, true, 10), (108, true, 10), (109, true, 242), (110, true, 10), (111, true, 10), (112, true, 10), (113, true, 10), (114, true, 5616), (115, true, 121), (117, true, 121), (119, true, 10), (120, true, 121), (122, true, 5364), (123, true, 10), (124, true, 242), (125, true, 10), (126, true, 10), (127, true, 10), (128, true, 10), (129, true, 10), (130, true, 242), (131, true, 10), (132, true, 10), (133, true, 10), (134, true, 10), (135, true, 242), (136, true, 10), (137, true, 242), (138, true, 484), (140, true, 10), (141, true, 10), (142, true, 10), (143, true, 10), (144, true, 121), (147, true, 121), (148, true, 10), (149, true, 121), (151, true, 10), (152, true, 242), (153, true, 10), (154, true, 2), (155, true, 8), (156, true, 10), (157, true, 10), (158, true, 10), (159, true, 242), (160, true, 10), (161, true, 10), (162, true, 10), (163, true, 10), (164, true, 242), (165, true, 10), (166, true, 242), (167, true, 484), (169, true, 10), (170, true, 10), (171, true, 10), (172, true, 10), (173, true, 91), (174, true, 242), (175, true, 30), (177, true, 242), (178, true, 242), (179, true, 121), (181, true, 10), (183, true, 10), (184, true, 131), (185, true, 222), (189, true, 242), (190, true, 10), (191, true, 242), (194, true, 484), (195, true, 10), (196, true, 10), (197, true, 6), (198, true, 4), (199, true, 10), (200, true, 242), (201, true, 10), (202, true, 242), (203, true, 484), (205, true, 10), (206, true, 10), (207, true, 10), (208, true, 10), (209, true, 242), (210, true, 484), (212, true, 10), (213, true, 484), (215, true, 10), (217, true, 121), (218, true, 2672), (219, true, 252), (220, true, 2672), (221, true, 252), (222, true, 252), (223, true, 242), (224, true, 10), (225, true, 10688), (226, false, 10), (227, false, 5364), (228, false, 2420), (229, true, 494), (230, true, 5616)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse172_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf345 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse172)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (7, true, 1), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (13, true, 23), (16, true, 1), (17, true, 1), (18, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (63, true, 1), (64, true, 1), (80, true, 1), (81, true, 1), (92, true, 1), (93, true, 1), (94, true, 25), (95, true, 1), (98, true, 1), (102, true, 35), (116, true, 2), (118, true, 2), (121, true, 2), (122, true, 22), (139, true, 2), (145, true, 1), (146, true, 1), (147, true, 2), (150, true, 2), (168, true, 2), (176, true, 4), (180, true, 4), (182, true, 2), (186, true, 4), (187, true, 1), (188, true, 1), (192, true, 1), (193, true, 1), (204, true, 2), (211, true, 2), (214, true, 2), (216, true, 1), (220, true, 1), (221, true, 1), (222, true, 1), (226, false, 1), (227, false, 22), (228, true, 27), (229, false, 1), (230, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse172_subset r hr


end ProofLab.Erdos1011N41
