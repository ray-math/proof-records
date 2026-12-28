import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse12)
    (cert := [(0, true, 1599), (2, true, 1599), (4, true, 1534), (6, true, 455), (7, true, 1534), (8, true, 260), (9, true, 1079), (13, true, 1534), (14, true, 65), (15, true, 65), (16, true, 65), (17, true, 65), (18, true, 65), (19, true, 65), (20, true, 65), (21, true, 65), (22, true, 65), (23, true, 65), (24, true, 65), (25, true, 65), (26, true, 65), (27, true, 65), (28, true, 65), (29, true, 236), (30, true, 236), (31, true, 65), (32, true, 39), (33, true, 26), (34, true, 65), (35, true, 65), (36, true, 65), (37, true, 65), (38, true, 65), (39, true, 65), (40, true, 65), (41, true, 13), (42, true, 52), (43, true, 65), (44, true, 65), (45, true, 65), (46, true, 65), (47, true, 65), (48, true, 65), (50, true, 472), (51, true, 65), (52, true, 65), (53, true, 65), (54, true, 65), (55, true, 767), (57, true, 767), (59, true, 65), (60, true, 767), (62, true, 65), (63, true, 472), (64, true, 65), (65, true, 65), (66, true, 65), (67, true, 65), (68, true, 65), (69, true, 472), (72, true, 65), (73, true, 65), (74, true, 65), (75, true, 65), (76, true, 472), (78, true, 65), (79, true, 472), (81, true, 1298), (82, true, 590), (83, true, 118), (84, true, 65), (85, true, 65), (86, true, 65), (87, true, 65), (88, true, 65), (89, true, 65), (90, true, 15010), (94, true, 65), (95, true, 65), (96, true, 1534), (97, true, 1599), (98, true, 16544), (99, true, 65), (100, true, 1534), (101, true, 65), (102, true, 65), (103, true, 65), (104, true, 65), (105, true, 65), (106, true, 65), (107, true, 472), (108, true, 65), (109, true, 65), (110, true, 65), (111, true, 65), (112, true, 767), (115, true, 767), (116, true, 65), (117, true, 767), (118, true, 1534), (119, true, 1599), (120, true, 65), (121, true, 472), (122, true, 65), (123, true, 65), (124, true, 65), (125, true, 65), (126, true, 65), (127, true, 472), (128, true, 65), (129, true, 65), (130, true, 65), (131, true, 26), (132, true, 39), (134, true, 472), (135, true, 65), (136, true, 472), (137, true, 2006), (138, true, 65), (139, true, 65), (140, true, 52), (141, true, 13), (142, true, 65), (143, true, 767), (145, true, 507), (146, true, 260), (147, true, 65), (148, true, 767), (149, true, 65), (150, true, 472), (151, true, 65), (152, true, 65), (153, true, 65), (154, true, 65), (155, true, 65), (156, true, 472), (157, true, 65), (158, true, 65), (159, true, 65), (160, true, 65), (161, true, 472), (163, true, 65), (164, true, 472), (165, true, 2006), (166, true, 65), (167, true, 65), (168, true, 65), (169, true, 65), (170, true, 767), (172, true, 1534), (173, true, 472), (174, true, 1534), (175, true, 767), (178, true, 65), (179, true, 65), (180, true, 832), (182, true, 65), (184, true, 1339), (185, true, 354), (186, true, 118), (187, true, 65), (188, true, 472), (189, true, 2006), (190, true, 65), (191, true, 65), (192, true, 65), (193, true, 65), (194, true, 472), (195, true, 65), (196, true, 472), (197, true, 2006), (198, true, 65), (199, true, 65), (200, true, 65), (201, true, 65), (202, true, 472), (205, true, 1534), (206, true, 472), (207, true, 65), (208, true, 2006), (209, true, 65), (210, true, 472), (211, true, 295), (212, true, 1599), (213, true, 1599), (214, true, 16609), (215, true, 1599), (216, true, 1599), (217, true, 1534), (218, true, 65), (219, false, 15010), (221, false, 65), (222, true, 19677), (223, true, 1534), (224, true, 3133)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t6_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 6 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t6_sparse12)
    (cert := [(0, true, 117), (1, true, 117), (2, true, 117), (3, true, 117), (4, true, 117), (5, true, 117), (7, true, 117), (9, true, 117), (10, true, 13), (11, true, 68), (12, true, 49), (13, true, 117), (30, true, 34), (49, true, 34), (56, true, 65), (57, true, 52), (58, true, 13), (60, true, 13), (61, true, 52), (63, true, 34), (70, true, 19), (71, true, 15), (76, true, 2), (77, true, 32), (79, true, 34), (80, true, 66), (81, true, 83), (82, true, 15), (90, true, 1160), (91, true, 117), (92, true, 117), (93, true, 1277), (107, true, 34), (113, true, 65), (114, true, 65), (117, true, 65), (121, true, 34), (127, true, 34), (133, true, 34), (136, true, 34), (137, true, 164), (143, true, 65), (144, true, 65), (148, true, 65), (150, true, 34), (156, true, 34), (162, true, 34), (164, true, 34), (165, true, 164), (170, true, 117), (171, true, 52), (172, true, 26), (173, true, 34), (174, true, 52), (176, true, 26), (177, true, 117), (179, true, 39), (181, true, 117), (182, true, 13), (183, true, 26), (186, true, 34), (188, true, 34), (189, true, 164), (194, true, 34), (196, true, 34), (197, true, 164), (203, true, 34), (204, true, 81), (206, true, 83), (208, true, 164), (210, true, 34), (211, true, 31), (212, true, 117), (213, true, 117), (214, true, 1277), (216, true, 117), (219, false, 1160), (221, true, 1511)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t6_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
