import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse4)
    (cert := [(78, true, 1), (86, true, 1), (87, true, 1), (189, true, 1), (194, false, 1), (198, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t7_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 7 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t7_sparse4)
    (cert := [(0, true, 28782), (1, true, 28782), (2, true, 27612), (3, true, 8190), (4, true, 27612), (5, true, 27612), (6, true, 19422), (7, true, 650), (8, true, 27612), (9, true, 19216), (10, true, 8396), (11, true, 1170), (12, true, 1170), (13, true, 1170), (14, true, 1170), (15, true, 1170), (16, true, 1170), (17, true, 1170), (18, true, 1170), (19, true, 1170), (20, true, 1170), (21, true, 1170), (22, true, 1170), (23, true, 1170), (24, true, 1170), (25, true, 1170), (26, true, 8396), (27, true, 1170), (28, true, 1170), (29, true, 1170), (30, true, 1170), (31, true, 1170), (32, true, 1170), (33, true, 1170), (34, true, 1170), (35, true, 1170), (36, true, 1170), (37, true, 1170), (38, true, 1170), (39, true, 1170), (40, true, 1170), (41, true, 1170), (42, true, 1170), (43, true, 8396), (44, true, 1170), (45, true, 1170), (46, true, 1170), (47, true, 702), (48, true, 468), (49, true, 14131), (50, true, 14131), (51, true, 1170), (52, true, 14131), (53, true, 1170), (54, true, 8396), (55, true, 1170), (56, true, 1170), (57, true, 1170), (58, true, 1170), (59, true, 1170), (60, true, 1774), (61, true, 6622), (62, true, 1170), (63, true, 1170), (64, true, 1170), (65, true, 1170), (66, true, 8396), (67, true, 1170), (68, true, 8396), (69, true, 21640), (70, true, 12594), (71, true, 2424), (72, true, 1170), (73, true, 1170), (74, true, 1170), (75, true, 1170), (76, true, 1170), (77, true, 1170), (78, true, 294862), (79, true, 702), (80, true, 468), (81, true, 1170), (82, true, 27612), (83, true, 28782), (84, true, 322474), (85, true, 1170), (88, true, 1170), (89, true, 1170), (90, true, 1170), (91, true, 1170), (92, true, 1170), (93, true, 1170), (94, true, 8396), (95, true, 1170), (96, true, 1170), (97, true, 1170), (98, true, 468), (99, true, 702), (100, true, 14131), (101, true, 14131), (102, true, 1170), (103, true, 14131), (104, true, 1170), (105, true, 8396), (106, true, 1170), (107, true, 1170), (108, true, 936), (109, true, 234), (110, true, 1170), (111, true, 1170), (112, true, 8396), (113, true, 1170), (114, true, 1170), (115, true, 1170), (116, true, 1170), (117, true, 5972), (118, true, 2424), (119, true, 1170), (120, true, 8396), (121, true, 36658), (122, true, 1170), (123, true, 1170), (124, true, 1170), (125, true, 1170), (126, true, 14131), (127, true, 13481), (128, true, 650), (129, true, 1170), (130, true, 14131), (131, true, 1170), (132, true, 8396), (133, true, 1170), (134, true, 1170), (135, true, 1170), (136, true, 1170), (137, true, 1170), (138, true, 8396), (139, true, 1170), (140, true, 1170), (141, true, 1170), (142, true, 1170), (143, true, 8396), (144, true, 1170), (145, true, 8396), (146, true, 36658), (147, true, 1170), (148, true, 1170), (149, true, 1170), (150, true, 1170), (151, true, 13481), (152, true, 27612), (153, true, 1300), (154, true, 8396), (155, true, 13481), (156, true, 27482), (157, true, 1430), (158, true, 1170), (159, true, 28782), (160, true, 520), (161, true, 520), (162, true, 12571), (163, true, 8396), (164, true, 1170), (165, true, 8396), (166, true, 36658), (167, true, 1170), (168, true, 1170), (169, true, 1170), (170, true, 1170), (171, true, 8396), (172, true, 1170), (173, true, 8396), (174, true, 36658), (175, true, 1170), (176, true, 1170), (177, true, 1170), (178, true, 1170), (179, true, 8396), (180, true, 25838), (181, true, 10820), (182, true, 1170), (183, true, 36658), (184, true, 1170), (185, true, 8396), (186, true, 5735), (187, true, 28782), (188, true, 28782), (189, true, 323644), (190, true, 28782), (191, true, 28782), (192, true, 27612), (193, true, 1170), (194, false, 294862), (196, false, 1170), (197, true, 378868)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t7_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
