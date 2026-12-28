import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse15)
    (cert := [(0, true, 207), (3, true, 54), (4, true, 39), (5, true, 246), (6, true, 36), (7, true, 81), (8, true, 237), (9, true, 201), (10, true, 156), (11, true, 79), (12, true, 9), (13, true, 9), (14, true, 3), (15, true, 6), (16, true, 9), (17, true, 9), (18, true, 9), (19, true, 9), (20, true, 9), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 9), (25, true, 9), (26, true, 9), (27, true, 9), (28, true, 237), (31, true, 79), (32, true, 9), (33, true, 9), (34, true, 9), (35, true, 9), (36, true, 9), (37, true, 9), (38, true, 9), (39, true, 9), (40, true, 9), (41, true, 9), (42, true, 9), (43, true, 9), (44, true, 9), (45, true, 9), (46, true, 9), (47, true, 9), (48, true, 79), (49, true, 237), (50, true, 9), (51, true, 9), (52, true, 9), (53, true, 9), (54, true, 158), (57, true, 158), (58, true, 9), (59, true, 158), (61, true, 9), (62, true, 237), (63, true, 79), (66, true, 9), (67, true, 9), (68, true, 9), (69, true, 9), (70, true, 9), (72, true, 237), (73, true, 79), (74, true, 9), (75, true, 9), (76, true, 9), (77, true, 9), (79, true, 237), (81, true, 79), (82, true, 9), (83, true, 79), (84, true, 237), (86, true, 9), (87, true, 2977), (88, true, 395), (89, true, 9), (91, true, 774), (92, true, 9), (93, true, 9), (94, true, 9), (95, true, 9), (96, true, 9), (97, true, 237), (98, true, 9), (99, true, 9), (100, true, 9), (101, true, 9), (102, true, 9), (103, true, 6), (104, true, 3), (105, true, 316), (106, true, 9), (107, true, 9), (108, true, 9), (109, true, 9), (111, true, 158), (112, true, 79), (113, true, 79), (114, true, 9), (115, true, 158), (116, true, 9), (117, true, 316), (118, true, 9), (119, true, 9), (120, true, 9), (121, true, 9), (122, true, 9), (123, true, 316), (124, true, 9), (125, true, 9), (126, true, 9), (127, true, 9), (128, true, 316), (129, true, 9), (131, true, 316), (133, true, 9), (134, true, 158), (136, true, 158), (137, true, 9), (138, true, 158), (140, true, 9), (141, true, 316), (142, true, 9), (143, true, 9), (144, true, 9), (145, true, 9), (146, true, 9), (147, true, 316), (148, true, 9), (149, true, 9), (150, true, 9), (151, true, 9), (152, true, 316), (153, true, 9), (155, true, 316), (156, true, 9), (157, true, 79), (158, true, 79), (159, true, 183), (160, true, 88), (161, true, 9), (162, true, 36), (163, true, 316), (164, true, 158), (165, true, 79), (166, true, 237), (168, true, 9), (169, true, 88), (170, true, 88), (171, true, 88), (172, true, 210), (173, true, 316), (174, true, 9), (175, true, 316), (176, true, 9), (177, true, 316), (178, true, 9), (179, true, 316), (180, true, 9), (181, true, 316), (183, true, 158), (184, true, 246), (185, true, 246), (186, true, 246), (187, true, 246), (188, true, 246), (189, true, 237), (190, true, 9), (192, false, 2977), (193, false, 395), (194, false, 774), (196, true, 237)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse15)
    (cert := [(1, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 1), (29, true, 3), (30, true, 1), (48, true, 1), (49, true, 3), (55, true, 2), (56, true, 2), (60, true, 2), (64, true, 2), (65, true, 2), (71, true, 3), (73, true, 1), (78, true, 3), (80, true, 1), (83, true, 2), (85, true, 2), (87, true, 37), (88, true, 11), (90, true, 3), (105, true, 4), (110, true, 2), (112, true, 1), (113, true, 1), (115, true, 2), (117, true, 4), (123, true, 4), (128, true, 4), (130, true, 2), (132, true, 2), (134, true, 1), (135, true, 1), (136, true, 2), (138, true, 1), (139, true, 1), (141, true, 4), (147, true, 4), (152, true, 4), (154, true, 4), (157, true, 3), (160, true, 1), (161, true, 2), (163, true, 4), (165, true, 1), (166, true, 3), (167, true, 2), (169, true, 3), (172, true, 3), (173, true, 4), (175, true, 4), (177, true, 4), (179, true, 4), (181, true, 3), (182, true, 1), (183, true, 2), (186, true, 3), (187, true, 3), (188, true, 3), (189, true, 3), (192, false, 37), (193, false, 11), (195, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse15_subset r hr


end ProofLab.Erdos1011N41
