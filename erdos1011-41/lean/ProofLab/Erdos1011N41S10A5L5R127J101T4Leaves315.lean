import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse315

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf630 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(760, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse315)
    (cert := [(0, true, 49), (3, true, 49), (6, true, 12), (7, true, 15), (8, true, 46), (9, true, 34), (10, true, 31), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 46), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 1), (44, true, 2), (45, true, 3), (47, true, 46), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (53, true, 23), (55, true, 23), (57, true, 3), (59, true, 6), (60, true, 17), (61, true, 3), (62, true, 46), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (71, true, 46), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 46), (78, true, 1), (79, true, 2), (82, true, 46), (83, true, 3), (84, true, 296), (86, true, 1), (87, true, 2), (88, true, 155), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, true, 3), (94, true, 229), (96, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 46), (103, true, 3), (104, true, 3), (105, true, 3), (106, true, 3), (107, true, 23), (109, true, 23), (111, true, 3), (112, true, 23), (114, true, 46), (115, true, 46), (116, true, 26), (117, true, 3), (118, true, 46), (119, true, 3), (120, true, 3), (121, true, 3), (122, true, 3), (123, true, 3), (124, true, 46), (125, true, 3), (126, true, 3), (127, true, 3), (128, true, 3), (130, true, 46), (131, true, 3), (133, true, 46), (134, true, 3), (136, true, 23), (138, true, 46), (139, true, 23), (141, true, 3), (143, true, 23), (145, true, 3), (147, true, 46), (148, true, 3), (149, true, 3), (150, true, 3), (151, true, 3), (152, true, 3), (154, true, 46), (155, true, 3), (156, true, 3), (157, true, 3), (158, true, 3), (159, true, 46), (160, true, 3), (162, true, 46), (163, true, 3), (165, true, 32), (166, true, 49), (167, true, 49), (168, true, 46), (169, true, 23), (172, true, 46), (173, true, 23), (174, true, 46), (176, true, 3), (179, true, 26), (180, true, 43), (185, true, 46), (186, true, 3), (187, true, 46), (188, true, 3), (189, true, 46), (190, true, 3), (193, true, 46), (194, true, 3), (195, true, 46), (197, true, 23), (198, true, 49), (199, true, 49), (200, true, 49), (201, true, 49), (202, true, 49), (203, true, 46), (204, true, 3), (206, false, 296), (208, false, 155), (209, false, 229), (210, true, 130), (213, true, 118), (214, true, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse315_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf631 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse315)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 21), (4, true, 21), (5, true, 21), (8, true, 21), (9, true, 21), (10, true, 21), (11, true, 3), (27, true, 21), (28, true, 3), (46, true, 21), (47, true, 3), (52, true, 21), (54, true, 3), (56, true, 24), (58, true, 18), (60, true, 6), (62, true, 21), (63, true, 3), (69, true, 18), (70, true, 6), (76, true, 12), (77, true, 12), (80, true, 9), (81, true, 15), (84, true, 261), (85, true, 21), (88, true, 75), (95, true, 21), (102, true, 24), (108, true, 24), (110, true, 24), (112, true, 3), (113, true, 21), (118, true, 24), (124, true, 24), (129, true, 24), (132, true, 24), (135, true, 21), (137, true, 3), (140, true, 24), (142, true, 21), (144, true, 3), (146, true, 24), (153, true, 24), (159, true, 24), (161, true, 24), (164, true, 59), (170, true, 19), (171, true, 29), (172, true, 24), (173, true, 21), (175, true, 27), (177, true, 21), (178, true, 3), (181, true, 25), (182, true, 23), (183, true, 21), (184, true, 3), (185, true, 24), (187, true, 24), (189, true, 24), (191, true, 3), (192, true, 21), (195, true, 24), (196, true, 12), (198, true, 21), (199, true, 21), (202, true, 21), (203, true, 21), (206, false, 261), (207, true, 21), (208, false, 75), (209, true, 21), (210, false, 59)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse315_subset r hr


end ProofLab.Erdos1011N41
