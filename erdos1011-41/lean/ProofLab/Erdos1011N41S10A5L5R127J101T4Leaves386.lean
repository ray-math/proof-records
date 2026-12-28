import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse386

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf772 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse386)
    (cert := [(1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 10), (30, true, 3), (47, true, 3), (53, true, 6), (54, true, 12), (55, true, 4), (56, true, 10), (57, true, 12), (59, true, 2), (60, true, 12), (61, true, 8), (63, true, 3), (69, true, 3), (75, true, 3), (78, true, 3), (80, true, 12), (81, true, 3), (95, true, 3), (101, true, 6), (102, true, 12), (103, true, 4), (104, true, 2), (105, true, 12), (106, true, 8), (108, true, 10), (109, true, 12), (111, true, 12), (112, true, 12), (114, true, 3), (122, true, 3), (127, true, 3), (131, true, 3), (133, true, 242), (136, true, 22), (138, true, 22), (142, true, 22), (144, true, 3), (151, true, 3), (157, true, 3), (160, true, 3), (165, true, 44), (166, true, 3), (170, true, 44), (172, true, 22), (175, true, 44), (176, true, 12), (177, true, 10), (178, true, 3), (180, true, 3), (183, true, 3), (187, true, 3), (189, true, 3), (191, true, 3), (192, true, 8), (194, true, 12), (197, true, 12), (198, true, 12), (199, true, 12), (202, true, 12), (204, true, 24), (205, false, 3), (209, false, 242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse386_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf773 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse386)
    (cert := [(0, true, 21), (3, true, 21), (5, true, 4), (6, true, 7), (7, true, 6), (8, true, 20), (10, true, 13), (11, true, 14), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 20), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (48, true, 20), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (54, true, 10), (56, true, 10), (58, true, 1), (61, true, 10), (62, true, 1), (63, true, 20), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (70, true, 20), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (76, true, 20), (77, true, 1), (78, true, 20), (79, true, 1), (80, true, 20), (81, true, 124), (82, true, 4), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 143), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 1), (96, true, 20), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (102, true, 10), (105, true, 10), (107, true, 1), (108, true, 21), (109, true, 17), (110, true, 21), (111, true, 20), (112, true, 20), (113, true, 1), (115, true, 20), (116, true, 1), (117, true, 1), (118, true, 1), (119, true, 1), (120, true, 1), (121, true, 20), (123, true, 1), (124, true, 1), (125, true, 1), (126, true, 1), (128, true, 20), (129, true, 1), (130, true, 20), (132, true, 1), (134, true, 21), (135, true, 10), (137, true, 10), (139, true, 1), (140, true, 2), (141, true, 8), (143, true, 1), (145, true, 20), (146, true, 1), (147, true, 1), (148, true, 1), (149, true, 1), (150, true, 1), (152, true, 20), (153, true, 1), (154, true, 1), (155, true, 1), (156, true, 1), (158, true, 20), (159, true, 1), (161, true, 20), (162, true, 1), (163, true, 20), (164, true, 10), (167, true, 20), (168, true, 10), (169, true, 20), (171, true, 1), (173, true, 19), (174, true, 11), (178, true, 20), (179, true, 1), (181, true, 20), (182, true, 1), (184, true, 20), (185, true, 1), (186, true, 20), (188, true, 1), (190, true, 20), (193, true, 10), (194, true, 21), (195, true, 21), (196, true, 21), (197, true, 21), (198, true, 21), (199, true, 20), (200, true, 1), (202, true, 20), (203, false, 1), (204, true, 40), (205, false, 124), (206, false, 4), (208, true, 49), (209, true, 21), (210, false, 143)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse386_subset r hr


end ProofLab.Erdos1011N41
