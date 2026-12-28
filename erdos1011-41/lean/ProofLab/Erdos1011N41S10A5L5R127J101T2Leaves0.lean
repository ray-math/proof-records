import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse0)
    (cert := [(4, true, 20), (13, true, 30), (52, true, 20), (53, true, 10), (54, true, 20), (55, true, 10), (57, true, 4), (58, true, 2), (59, true, 24), (99, true, 330), (102, true, 30), (104, true, 30), (107, true, 30), (124, true, 10), (125, true, 20), (126, true, 10), (127, true, 20), (130, true, 2), (131, true, 4), (132, true, 24), (150, true, 60), (153, true, 60), (155, true, 20), (157, true, 50), (158, true, 4), (163, true, 64), (167, true, 30), (180, true, 15), (191, false, 330)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse0)
    (cert := [(0, true, 314), (1, true, 222), (2, true, 310), (3, true, 2268), (4, true, 92), (5, true, 310), (6, true, 20), (7, true, 16), (8, true, 186), (9, true, 186), (10, true, 310), (11, true, 290), (12, true, 294), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 124), (30, true, 124), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 248), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 310), (55, true, 310), (56, true, 4), (59, true, 310), (60, true, 4), (61, true, 186), (62, true, 62), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 248), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 124), (74, true, 62), (75, true, 62), (76, true, 4), (77, true, 248), (78, true, 4), (79, true, 3942), (80, true, 388), (81, true, 4), (82, true, 462), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 248), (95, true, 4), (96, true, 4), (97, true, 4), (98, true, 4), (100, true, 1672), (101, true, 1958), (103, true, 310), (105, true, 4), (106, true, 310), (108, true, 4), (109, true, 248), (110, true, 4), (111, true, 4), (112, true, 4), (113, true, 4), (114, true, 4), (115, true, 248), (116, true, 4), (117, true, 4), (118, true, 4), (119, true, 4), (120, true, 248), (121, true, 4), (122, true, 248), (123, true, 4), (124, true, 310), (128, true, 310), (129, true, 4), (130, true, 310), (133, true, 4), (134, true, 248), (135, true, 4), (136, true, 4), (137, true, 4), (138, true, 4), (139, true, 4), (140, true, 248), (141, true, 4), (142, true, 4), (143, true, 4), (144, true, 4), (145, true, 248), (146, true, 4), (147, true, 248), (148, true, 4), (149, true, 620), (151, true, 248), (152, true, 310), (153, true, 310), (154, true, 4), (156, true, 310), (159, true, 314), (160, true, 4), (161, true, 4), (162, true, 4), (163, true, 290), (164, true, 4), (165, true, 274), (166, true, 36), (168, true, 248), (169, true, 4), (170, true, 248), (171, true, 4), (172, true, 248), (173, true, 4), (174, true, 202), (175, true, 46), (176, true, 4), (177, true, 248), (178, true, 93), (179, true, 62), (181, true, 314), (182, true, 314), (183, true, 314), (184, true, 314), (185, true, 314), (186, true, 310), (187, true, 4), (188, false, 3942), (189, false, 388), (190, false, 462), (191, true, 1672), (194, false, 2268)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
