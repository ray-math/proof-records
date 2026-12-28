import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse350

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf700 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse350)
    (cert := [(0, true, 66), (2, true, 1), (3, true, 67), (5, true, 32), (6, true, 18), (7, true, 21), (8, true, 64), (9, true, 44), (10, true, 46), (11, true, 43), (13, true, 2), (14, true, 1), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 64), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 64), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (53, true, 32), (57, true, 32), (58, true, 3), (60, true, 6), (61, true, 26), (62, true, 3), (63, true, 64), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (69, true, 3), (71, true, 64), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 3), (77, true, 64), (78, true, 3), (80, true, 64), (81, true, 3), (83, true, 652), (85, true, 67), (86, true, 258), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, true, 64), (94, true, 3), (95, true, 3), (96, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 64), (101, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 64), (106, true, 64), (107, true, 67), (108, true, 32), (110, true, 32), (112, true, 3), (113, true, 32), (116, true, 3), (117, true, 64), (118, true, 3), (119, true, 3), (120, true, 3), (121, true, 3), (122, true, 3), (123, true, 64), (124, true, 3), (125, true, 3), (126, true, 3), (127, true, 3), (129, true, 64), (130, true, 3), (131, true, 64), (132, true, 3), (133, true, 9), (135, true, 23), (136, true, 12), (137, true, 20), (139, true, 3), (141, true, 32), (142, true, 3), (143, true, 64), (144, true, 3), (145, true, 3), (146, true, 3), (147, true, 3), (148, true, 3), (149, true, 64), (150, true, 3), (151, true, 3), (152, true, 3), (153, true, 2), (154, true, 1), (155, true, 64), (158, true, 3), (159, true, 64), (160, true, 3), (161, true, 64), (162, true, 23), (163, true, 9), (165, true, 64), (166, true, 32), (167, true, 52), (169, true, 12), (170, true, 3), (172, true, 35), (173, true, 61), (178, true, 64), (179, true, 3), (180, true, 64), (181, true, 3), (184, true, 64), (185, true, 3), (186, true, 64), (187, true, 3), (189, true, 64), (191, true, 32), (192, true, 67), (193, true, 67), (194, true, 67), (195, true, 67), (196, true, 67), (197, true, 64), (198, true, 3), (201, false, 3), (203, false, 652), (204, false, 258), (206, true, 195), (207, true, 64), (208, true, 67)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse350_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf701 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse350)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (29, true, 2), (46, true, 1), (47, true, 1), (52, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (59, true, 1), (60, true, 1), (64, true, 2), (70, true, 1), (71, true, 1), (76, true, 2), (79, true, 2), (82, true, 1), (83, true, 19), (84, true, 8), (87, true, 14), (100, true, 2), (109, true, 2), (111, true, 2), (114, true, 2), (115, true, 13), (117, true, 2), (123, true, 2), (128, true, 2), (131, true, 2), (133, true, 1), (134, true, 1), (137, true, 1), (138, true, 1), (140, true, 2), (143, true, 2), (149, true, 2), (156, true, 1), (157, true, 1), (159, true, 2), (164, true, 4), (165, true, 2), (168, true, 4), (171, true, 2), (174, true, 4), (175, true, 1), (176, true, 1), (177, true, 2), (180, true, 2), (182, true, 1), (183, true, 1), (186, true, 2), (188, true, 2), (190, true, 1), (192, true, 1), (195, true, 1), (196, true, 1), (197, true, 1), (200, true, 1), (202, false, 13), (203, false, 19), (204, true, 14), (207, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse350_subset r hr


end ProofLab.Erdos1011N41
