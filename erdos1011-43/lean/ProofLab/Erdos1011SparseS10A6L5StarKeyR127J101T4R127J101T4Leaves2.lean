import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T4R127J101T4Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse2)
    (cert := [(0, true, 182), (3, true, 182), (5, true, 182), (7, true, 26), (9, true, 156), (10, true, 182), (11, true, 182), (13, true, 182), (14, true, 182), (20, true, 182), (21, true, 182), (22, true, 182), (24, true, 70), (27, true, 70), (28, true, 104), (31, true, 104), (34, true, 104), (39, true, 70), (41, true, 70), (45, true, 28), (46, true, 42), (48, true, 42), (49, true, 28), (51, true, 84), (53, true, 112), (54, true, 56), (55, true, 2254), (64, true, 2436), (65, true, 182), (68, true, 70), (70, true, 104), (71, true, 26), (72, true, 78), (75, true, 78), (76, true, 26), (83, true, 70), (85, true, 70), (89, true, 70), (93, true, 70), (97, true, 252), (99, true, 104), (101, true, 104), (104, true, 104), (108, true, 70), (110, true, 70), (113, true, 70), (116, true, 70), (120, true, 252), (121, true, 78), (122, true, 182), (124, true, 26), (125, true, 70), (128, true, 156), (129, true, 78), (132, true, 52), (134, true, 26), (135, true, 182), (136, true, 78), (138, true, 26), (139, true, 26), (141, true, 70), (145, true, 70), (148, true, 252), (149, true, 70), (152, true, 70), (155, true, 28), (156, true, 112), (157, true, 112), (160, true, 70), (166, true, 252), (169, true, 13), (170, true, 70), (171, true, 8), (172, true, 182), (174, true, 2436), (175, true, 182), (176, true, 182), (178, false, 252), (179, false, 2254), (181, true, 2618)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse2)
    (cert := [(0, true, 12), (5, true, 12), (7, true, 12), (8, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (16, true, 5), (17, true, 7), (18, true, 12), (23, true, 5), (26, true, 5), (29, true, 6), (31, true, 6), (34, true, 6), (35, true, 3), (37, true, 2), (41, true, 2), (42, true, 3), (43, true, 5), (48, true, 5), (52, true, 10), (53, true, 7), (55, true, 135), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 12), (63, true, 147), (67, true, 5), (70, true, 6), (71, true, 6), (74, true, 6), (82, true, 5), (86, true, 5), (87, true, 4), (88, true, 1), (91, true, 5), (96, true, 17), (98, true, 6), (100, true, 6), (103, true, 6), (107, true, 5), (111, true, 5), (112, true, 5), (115, true, 5), (119, true, 17), (121, true, 12), (122, true, 6), (127, true, 5), (128, true, 6), (132, true, 12), (135, true, 6), (137, true, 6), (138, true, 6), (140, true, 5), (143, true, 5), (147, true, 17), (149, true, 1), (150, true, 4), (153, true, 5), (158, true, 17), (162, true, 5), (164, true, 17), (170, true, 5), (171, true, 1), (172, true, 12), (173, true, 12), (174, true, 147), (176, true, 12), (178, false, 17), (179, false, 135), (180, true, 195)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse2)
    (cert := [(0, true, 328), (2, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (11, true, 14), (13, true, 14), (14, true, 14), (15, true, 12), (16, true, 14), (17, true, 14), (18, true, 14), (24, true, 14), (25, true, 14), (28, true, 14), (29, true, 6), (30, true, 12), (32, true, 8), (33, true, 10), (34, true, 10), (38, true, 14), (40, true, 14), (45, true, 14), (49, true, 14), (54, true, 40), (56, true, 328), (57, true, 520), (58, true, 314), (66, true, 14), (70, true, 20), (71, true, 2), (73, true, 18), (76, true, 20), (77, true, 192), (81, true, 14), (84, true, 14), (88, true, 14), (92, true, 14), (95, true, 40), (98, true, 14), (99, true, 6), (100, true, 14), (102, true, 6), (103, true, 4), (104, true, 14), (105, true, 2), (106, true, 14), (109, true, 14), (112, true, 14), (114, true, 14), (118, true, 40), (124, true, 46), (126, true, 14), (131, true, 46), (133, true, 14), (135, true, 4), (138, true, 42), (139, true, 14), (140, true, 14), (144, true, 14), (146, true, 40), (149, true, 14), (151, true, 14), (157, true, 40), (159, true, 14), (165, true, 40), (168, true, 4), (169, true, 3), (170, true, 6), (172, true, 314), (174, true, 328), (175, true, 14), (176, true, 14), (177, true, 14), (178, false, 40), (179, true, 848), (180, false, 314), (181, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse2)
    (cert := [(0, true, 268), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (6, true, 26), (7, true, 26), (11, true, 26), (13, true, 26), (14, true, 26), (18, true, 14), (19, true, 12), (23, true, 8), (25, true, 8), (28, true, 13), (31, true, 13), (34, true, 13), (36, true, 8), (41, true, 8), (44, true, 2), (47, true, 6), (48, true, 2), (50, true, 6), (51, true, 26), (53, true, 8), (56, true, 268), (58, true, 242), (66, true, 8), (69, true, 13), (71, true, 13), (75, true, 13), (78, true, 26), (79, true, 268), (80, true, 26), (81, true, 8), (84, true, 8), (88, true, 8), (90, true, 2), (94, true, 6), (95, true, 34), (99, true, 13), (100, true, 13), (104, true, 13), (106, true, 8), (109, true, 8), (112, true, 8), (117, true, 8), (118, true, 34), (122, true, 26), (123, true, 13), (126, true, 8), (128, true, 13), (130, true, 13), (132, true, 13), (135, true, 26), (136, true, 13), (140, true, 8), (142, true, 8), (146, true, 34), (149, true, 8), (154, true, 8), (157, true, 34), (161, true, 8), (163, true, 24), (167, true, 10), (170, true, 8), (171, true, 5), (172, true, 242), (174, true, 268), (175, true, 26), (176, true, 26), (178, false, 34), (179, true, 268), (180, false, 242), (181, true, 320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

