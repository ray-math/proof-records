import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse1)
    (cert := [(0, true, 738), (4, true, 706), (5, true, 5994), (7, true, 514), (8, true, 522), (11, true, 730), (12, true, 730), (13, true, 5986), (14, true, 216), (15, true, 208), (16, true, 442), (17, true, 458), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 24), (34, true, 288), (35, true, 272), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 584), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 730), (59, true, 730), (61, true, 8), (63, true, 338), (64, true, 392), (65, true, 8), (66, true, 438), (67, true, 146), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (74, true, 584), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 8), (79, true, 292), (80, true, 146), (81, true, 146), (82, true, 8), (84, true, 584), (85, true, 8), (86, true, 4030), (87, true, 6894), (88, true, 8), (89, true, 1036), (92, true, 1078), (93, true, 8), (94, true, 8), (95, true, 8), (96, true, 8), (97, true, 8), (98, true, 8), (99, true, 8), (100, true, 8), (101, true, 8), (102, true, 8), (103, true, 8), (104, true, 584), (106, true, 8), (107, true, 8), (108, true, 8), (109, true, 8), (110, true, 5994), (112, true, 4872), (113, true, 7022), (114, true, 730), (116, true, 8), (117, true, 5256), (118, true, 730), (119, true, 8), (121, true, 584), (122, true, 8), (123, true, 8), (124, true, 8), (125, true, 8), (126, true, 8), (127, true, 584), (129, true, 8), (130, true, 8), (131, true, 8), (132, true, 8), (133, true, 584), (135, true, 8), (136, true, 584), (137, true, 8), (139, true, 730), (140, true, 730), (142, true, 8), (143, true, 400), (144, true, 330), (145, true, 8), (146, true, 584), (148, true, 8), (149, true, 8), (150, true, 8), (151, true, 8), (152, true, 8), (153, true, 584), (155, true, 8), (156, true, 8), (157, true, 8), (158, true, 8), (160, true, 584), (161, true, 8), (163, true, 584), (164, true, 8), (165, true, 384), (166, true, 730), (167, true, 346), (168, true, 584), (170, true, 1460), (172, true, 8), (174, true, 730), (175, true, 738), (176, true, 714), (178, true, 8), (179, true, 730), (181, true, 584), (183, true, 8), (184, true, 584), (185, true, 8), (186, true, 584), (188, true, 8), (189, true, 470), (190, true, 114), (191, true, 8), (193, true, 584), (194, true, 219), (195, true, 146), (196, true, 738), (197, true, 738), (198, true, 738), (199, true, 738), (200, true, 738), (201, true, 730), (202, true, 8), (203, false, 4030), (204, false, 6894), (205, false, 1078), (206, true, 5994), (207, false, 5256), (208, false, 1036), (209, true, 11164)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 8), (3, true, 10), (6, true, 10), (9, true, 10), (10, true, 2), (11, true, 10), (14, true, 10), (15, true, 10), (35, true, 8), (53, true, 8), (58, true, 10), (60, true, 10), (62, true, 10), (67, true, 8), (73, true, 8), (79, true, 2), (80, true, 4), (81, true, 2), (83, true, 2), (84, true, 6), (87, true, 70), (90, true, 10), (91, true, 82), (92, true, 10), (105, true, 8), (110, true, 62), (111, true, 72), (115, true, 10), (118, true, 10), (120, true, 8), (128, true, 8), (133, true, 6), (134, true, 2), (136, true, 8), (138, true, 10), (141, true, 10), (143, true, 10), (147, true, 8), (154, true, 8), (159, true, 4), (160, true, 4), (162, true, 8), (165, true, 20), (169, true, 8), (170, true, 10), (171, true, 10), (173, true, 10), (177, true, 20), (180, true, 10), (182, true, 8), (184, true, 8), (187, true, 8), (189, true, 8), (192, true, 8), (194, true, 3), (195, true, 2), (196, true, 10), (197, true, 2), (198, true, 10), (199, true, 10), (200, true, 10), (201, true, 10), (204, false, 70), (205, false, 10), (206, true, 62), (208, true, 92), (210, false, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
