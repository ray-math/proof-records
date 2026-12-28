import ProofLab.Erdos1011N41S10A5L5R127J101T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse0)
    (cert := [(0, true, 69), (2, true, 27), (4, true, 96), (8, true, 18), (9, true, 27), (10, true, 33), (11, true, 93), (12, true, 66), (13, true, 60), (14, true, 31), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 31), (31, true, 93), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 93), (49, true, 31), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 62), (55, true, 62), (56, true, 3), (57, true, 62), (58, true, 3), (59, true, 93), (60, true, 31), (61, true, 3), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 3), (68, true, 31), (69, true, 93), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 93), (75, true, 31), (76, true, 3), (78, true, 93), (79, true, 31), (81, true, 3), (82, true, 1023), (83, true, 483), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, true, 3), (94, true, 3), (95, true, 3), (96, true, 3), (98, true, 124), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (103, true, 49), (104, true, 13), (106, true, 31), (107, true, 31), (108, true, 3), (110, true, 62), (111, true, 3), (112, true, 124), (113, true, 3), (114, true, 3), (115, true, 3), (116, true, 3), (117, true, 3), (118, true, 124), (119, true, 3), (120, true, 3), (121, true, 3), (122, true, 3), (123, true, 124), (124, true, 3), (125, true, 124), (128, true, 3), (130, true, 62), (133, true, 62), (134, true, 3), (135, true, 62), (136, true, 3), (137, true, 124), (138, true, 3), (139, true, 3), (140, true, 3), (141, true, 3), (142, true, 3), (143, true, 124), (144, true, 3), (145, true, 3), (146, true, 3), (147, true, 3), (148, true, 124), (149, true, 3), (150, true, 62), (152, true, 62), (154, true, 3), (155, true, 44), (156, true, 31), (157, true, 34), (158, true, 77), (159, true, 124), (160, true, 31), (161, true, 93), (162, true, 62), (163, true, 3), (165, true, 96), (166, true, 34), (167, true, 34), (168, true, 3), (169, true, 19), (171, true, 124), (172, true, 3), (173, true, 124), (176, true, 3), (177, true, 124), (178, true, 3), (181, true, 124), (183, true, 3), (184, true, 31), (185, true, 93), (187, true, 62), (189, true, 96), (190, true, 96), (191, true, 96), (192, true, 96), (193, true, 96), (194, true, 93), (195, true, 3), (197, false, 1023), (199, false, 483)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t7_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 7 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t7_sparse0)
    (cert := [(0, true, 308), (1, true, 308), (3, true, 308), (4, true, 308), (5, true, 264), (6, true, 308), (7, true, 308), (11, true, 44), (12, true, 308), (13, true, 308), (31, true, 280), (48, true, 280), (54, true, 176), (55, true, 176), (57, true, 176), (59, true, 280), (66, true, 28), (67, true, 28), (69, true, 224), (74, true, 280), (77, true, 84), (78, true, 112), (80, true, 84), (82, true, 3108), (84, true, 308), (97, true, 280), (103, true, 132), (105, true, 44), (107, true, 176), (109, true, 88), (110, true, 88), (112, true, 280), (118, true, 280), (123, true, 280), (126, true, 196), (127, true, 84), (129, true, 132), (131, true, 44), (132, true, 176), (135, true, 176), (137, true, 280), (143, true, 280), (148, true, 280), (151, true, 252), (153, true, 28), (155, true, 176), (157, true, 44), (158, true, 264), (159, true, 280), (160, true, 132), (161, true, 88), (162, true, 264), (164, true, 44), (165, true, 308), (166, true, 132), (167, true, 44), (170, true, 44), (171, true, 280), (174, true, 56), (175, true, 224), (177, true, 280), (179, true, 224), (180, true, 28), (182, true, 28), (185, true, 280), (186, true, 22), (187, true, 129), (188, true, 3), (189, true, 308), (190, true, 308), (193, true, 308), (194, true, 308), (197, false, 3108), (199, true, 308)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
