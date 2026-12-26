import ProofLab.Erdos1011SparseS10A5L5KeyR255J229T4R255J229T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t4_sparse0)
    (cert := [(0, true, 3420), (4, true, 1380), (8, true, 1440), (9, true, 1440), (10, true, 720), (11, true, 4620), (12, true, 3180), (13, true, 3180), (14, true, 3900), (15, true, 1100), (16, true, 180), (17, true, 180), (18, true, 180), (19, true, 180), (20, true, 180), (21, true, 120), (22, true, 60), (25, true, 2310), (26, true, 180), (27, true, 2860), (28, true, 2860), (29, true, 180), (30, true, 2860), (31, true, 180), (32, true, 180), (33, true, 180), (34, true, 180), (35, true, 180), (36, true, 180), (37, true, 180), (38, true, 180), (39, true, 180), (40, true, 180), (41, true, 180), (42, true, 2310), (44, true, 180), (45, true, 180), (46, true, 180), (47, true, 180), (48, true, 180), (49, true, 180), (50, true, 180), (51, true, 180), (52, true, 180), (53, true, 120), (54, true, 60), (55, true, 2310), (58, true, 180), (59, true, 180), (60, true, 180), (61, true, 180), (63, true, 180), (68, true, 2310), (70, true, 180), (71, true, 180), (72, true, 180), (73, true, 180), (75, true, 2310), (76, true, 180), (77, true, 2310), (80, true, 180), (81, true, 2860), (82, true, 2860), (83, true, 180), (84, true, 2860), (85, true, 4700), (86, true, 180), (87, true, 180), (88, true, 180), (89, true, 180), (90, true, 180), (91, true, 180), (92, true, 180), (93, true, 180), (94, true, 180), (95, true, 180), (96, true, 180), (97, true, 2310), (99, true, 180), (100, true, 180), (101, true, 180), (102, true, 180), (103, true, 180), (104, true, 180), (105, true, 180), (106, true, 180), (107, true, 180), (108, true, 180), (111, true, 2310), (112, true, 180), (113, true, 180), (114, true, 180), (115, true, 180), (116, true, 180), (118, true, 2310), (120, true, 180), (121, true, 180), (122, true, 180), (123, true, 180), (126, true, 2310), (127, true, 180), (129, true, 2310), (131, true, 180), (132, true, 1148), (133, true, 6768), (134, true, 664), (135, true, 2068), (136, true, 2068), (137, true, 4444), (138, true, 180), (139, true, 308), (140, true, 5108), (141, true, 920), (142, true, 1940), (143, true, 6640), (146, true, 5720), (147, true, 180), (151, true, 2310), (152, true, 180), (153, true, 180), (154, true, 180), (155, true, 180), (156, true, 180), (157, true, 2310), (160, true, 180), (161, true, 180), (162, true, 180), (163, true, 180), (164, true, 2310), (167, true, 180), (168, true, 2310), (172, true, 180), (173, true, 180), (177, true, 2310), (178, true, 180), (179, true, 180), (180, true, 180), (181, true, 180), (184, true, 2310), (185, true, 180), (188, true, 2310), (189, true, 180), (190, true, 2310), (193, true, 180), (195, true, 2310), (197, true, 180), (199, true, 2310), (202, true, 1155), (203, true, 1705), (204, true, 4800), (205, true, 4800), (206, true, 4800), (207, true, 4800), (208, true, 4800), (209, true, 4800), (210, true, 4800), (211, true, 4800), (212, true, 2490), (213, true, 4620), (214, true, 180), (215, false, 4700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t4_sparse0)
    (cert := [(1, true, 190), (4, true, 190), (6, true, 190), (7, true, 190), (11, true, 190), (12, true, 190), (13, true, 190), (14, true, 190), (24, true, 100), (27, true, 95), (28, true, 95), (30, true, 95), (42, true, 30), (43, true, 70), (56, true, 100), (74, true, 100), (77, true, 50), (79, true, 50), (81, true, 95), (82, true, 95), (84, true, 95), (97, true, 80), (98, true, 20), (109, true, 100), (117, true, 90), (118, true, 10), (125, true, 100), (128, true, 100), (132, true, 114), (133, true, 114), (134, true, 57), (135, true, 95), (136, true, 95), (137, true, 95), (140, true, 190), (142, true, 114), (143, true, 114), (144, true, 57), (145, true, 19), (146, true, 209), (148, true, 90), (150, true, 10), (159, true, 100), (165, true, 20), (166, true, 80), (171, true, 100), (176, true, 100), (183, true, 100), (186, true, 30), (187, true, 70), (191, true, 10), (192, true, 90), (196, true, 100), (198, true, 60), (200, true, 40), (202, true, 50), (203, true, 45), (205, true, 190), (206, true, 190), (207, true, 190), (210, true, 190), (211, true, 90), (212, true, 190), (213, true, 190), (218, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t4_sparse0)
    (cert := [(62, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (205, true, 1), (206, true, 1), (212, true, 1), (216, false, 1), (218, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R255J229t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R255J229t4_sparse0)
    (cert := [(2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (23, true, 14), (27, true, 20), (28, true, 20), (30, true, 20), (42, true, 14), (55, true, 12), (57, true, 2), (64, true, 40), (65, true, 40), (66, true, 40), (67, true, 14), (74, true, 14), (78, true, 14), (81, true, 20), (82, true, 20), (84, true, 20), (98, true, 14), (110, true, 14), (117, true, 2), (119, true, 12), (124, true, 14), (130, true, 14), (132, true, 24), (133, true, 24), (134, true, 12), (135, true, 20), (136, true, 20), (137, true, 20), (140, true, 40), (142, true, 24), (143, true, 24), (144, true, 12), (145, true, 4), (146, true, 44), (149, true, 4), (151, true, 10), (158, true, 2), (159, true, 12), (166, true, 14), (169, true, 2), (170, true, 12), (174, true, 4), (175, true, 10), (182, true, 14), (187, true, 14), (192, true, 14), (194, true, 14), (201, true, 14), (202, true, 7), (203, true, 13), (204, true, 40), (208, true, 40), (209, true, 26), (210, true, 40), (211, true, 40), (212, true, 40), (213, true, 40), (217, true, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

