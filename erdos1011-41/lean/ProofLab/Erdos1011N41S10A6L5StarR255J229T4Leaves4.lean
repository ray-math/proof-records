import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse4)
    (cert := [(0, true, 65), (1, true, 51), (3, true, 65), (6, true, 22), (7, true, 23), (8, true, 18), (12, true, 62), (13, true, 40), (14, true, 39), (15, true, 44), (16, true, 62), (17, true, 62), (18, true, 62), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 31), (27, true, 31), (28, true, 3), (30, true, 31), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 3), (58, true, 3), (59, true, 3), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 62), (65, true, 3), (66, true, 3), (67, true, 1), (68, true, 2), (69, true, 3), (70, true, 306), (73, true, 31), (74, true, 62), (75, true, 31), (76, true, 3), (78, true, 184), (79, true, 144), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, true, 3), (94, true, 3), (95, true, 3), (96, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 3), (106, true, 3), (107, true, 3), (108, true, 3), (109, true, 3), (110, true, 3), (111, true, 62), (113, true, 1), (114, true, 2), (115, true, 3), (116, true, 3), (117, true, 3), (118, true, 93), (119, true, 31), (120, true, 31), (121, true, 31), (122, true, 3), (123, true, 31), (124, true, 31), (126, true, 34), (127, true, 25), (128, true, 34), (129, true, 62), (131, true, 3), (132, true, 3), (133, true, 2), (134, true, 1), (135, true, 3), (136, true, 3), (137, true, 3), (138, true, 3), (139, true, 3), (140, true, 3), (141, true, 3), (142, true, 3), (143, true, 62), (146, true, 3), (147, true, 3), (148, true, 3), (149, true, 3), (150, true, 3), (151, true, 3), (152, true, 3), (153, true, 3), (154, true, 3), (155, true, 3), (156, true, 62), (158, true, 3), (159, true, 3), (160, true, 3), (161, true, 3), (162, true, 3), (164, true, 62), (166, true, 3), (167, true, 3), (168, true, 3), (169, true, 3), (170, true, 62), (173, true, 3), (174, true, 62), (176, true, 3), (179, true, 31), (180, true, 65), (181, true, 65), (182, true, 65), (183, true, 65), (184, true, 65), (185, true, 65), (186, true, 65), (187, true, 65), (188, true, 65), (189, true, 62), (190, true, 3), (191, true, 153), (192, false, 144), (194, false, 306), (195, true, 62)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse4)
    (cert := [(2, true, 6), (4, true, 5), (5, true, 6), (9, true, 6), (10, true, 6), (11, true, 1), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (26, true, 6), (27, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (63, true, 4), (64, true, 1), (71, true, 6), (72, true, 55), (75, true, 6), (77, true, 6), (78, true, 6), (112, true, 5), (118, true, 12), (121, true, 12), (124, true, 12), (125, true, 9), (126, true, 9), (127, true, 9), (128, true, 3), (130, true, 12), (144, true, 3), (145, true, 2), (157, true, 5), (163, true, 2), (165, true, 3), (171, true, 4), (172, true, 1), (175, true, 5), (177, true, 2), (178, true, 1), (180, true, 6), (181, true, 6), (182, true, 6), (183, true, 6), (184, true, 6), (185, true, 1), (186, true, 6), (187, true, 6), (188, true, 6), (189, true, 6), (192, false, 6), (194, true, 6), (195, false, 61)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse4_subset r hr


end ProofLab.Erdos1011N41
