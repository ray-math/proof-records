import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T4R255J229T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 5), (17, true, 10), (25, true, 10), (26, true, 10), (28, true, 10), (30, true, 10), (31, true, 10), (65, true, 10), (76, true, 10), (77, true, 10), (80, true, 10), (81, true, 40), (84, true, 10), (117, true, 10), (123, true, 12), (124, true, 6), (125, true, 2), (128, true, 20), (130, true, 12), (131, true, 12), (132, true, 6), (133, true, 12), (134, true, 2), (136, true, 20), (140, true, 20), (152, true, 10), (167, true, 5), (168, true, 5), (176, true, 5), (179, true, 5), (184, true, 5), (185, true, 5), (191, true, 10), (195, true, 5), (199, true, 10), (200, true, 10), (201, true, 10), (204, true, 10), (205, true, 10), (206, true, 10), (209, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse0)
    (cert := [(0, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 2), (15, true, 4), (16, true, 4), (17, true, 4), (25, true, 3), (26, true, 3), (30, true, 3), (63, true, 4), (64, true, 2), (74, true, 26), (76, true, 3), (77, true, 3), (82, true, 3), (83, true, 2), (116, true, 6), (123, true, 4), (124, true, 4), (125, true, 1), (126, true, 4), (127, true, 4), (128, true, 1), (130, true, 3), (131, true, 7), (132, true, 2), (135, true, 1), (136, true, 3), (137, true, 5), (139, true, 6), (153, true, 6), (167, true, 6), (175, true, 6), (184, true, 6), (189, true, 2), (190, true, 4), (196, true, 3), (198, true, 4), (199, true, 4), (200, true, 4), (204, true, 4), (205, true, 4), (206, true, 4), (210, false, 2), (212, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse0)
    (cert := [(0, true, 240), (3, true, 240), (7, true, 80), (8, true, 60), (9, true, 70), (10, true, 230), (11, true, 150), (12, true, 170), (13, true, 160), (15, true, 230), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 128), (26, true, 128), (27, true, 10), (29, true, 26), (30, true, 128), (31, true, 26), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 230), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (75, true, 230), (76, true, 128), (77, true, 128), (78, true, 10), (79, true, 26), (82, true, 542), (83, true, 462), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 10), (104, true, 10), (105, true, 10), (106, true, 10), (107, true, 10), (108, true, 10), (109, true, 10), (110, true, 10), (111, true, 10), (112, true, 10), (113, true, 10), (114, true, 10), (115, true, 10), (117, true, 230), (119, true, 10), (120, true, 10), (121, true, 10), (122, true, 10), (123, true, 76), (124, true, 282), (126, true, 102), (127, true, 102), (128, true, 154), (129, true, 10), (132, true, 256), (135, true, 112), (136, true, 160), (137, true, 86), (139, true, 256), (141, true, 10), (142, true, 10), (143, true, 10), (144, true, 10), (145, true, 10), (146, true, 10), (147, true, 10), (148, true, 10), (149, true, 10), (150, true, 10), (151, true, 10), (156, true, 230), (157, true, 10), (158, true, 10), (159, true, 10), (160, true, 10), (161, true, 10), (162, true, 10), (163, true, 10), (164, true, 10), (165, true, 10), (166, true, 10), (168, true, 230), (170, true, 10), (171, true, 10), (172, true, 10), (173, true, 10), (174, true, 10), (178, true, 230), (180, true, 10), (181, true, 10), (182, true, 10), (183, true, 10), (186, true, 230), (188, true, 10), (193, true, 230), (194, true, 10), (195, true, 13), (196, true, 102), (198, true, 240), (199, true, 240), (200, true, 240), (201, true, 240), (202, true, 240), (203, true, 240), (204, true, 240), (205, true, 240), (206, true, 240), (207, true, 230), (208, true, 10), (209, true, 414), (210, false, 488), (212, true, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R255J229t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R255J229t4_sparse0)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (5, true, 70), (6, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 70), (25, true, 35), (26, true, 35), (30, true, 35), (63, true, 60), (70, true, 70), (71, true, 70), (72, true, 70), (73, true, 70), (76, true, 35), (77, true, 35), (82, true, 35), (116, true, 50), (118, true, 10), (123, true, 42), (124, true, 42), (125, true, 21), (126, true, 35), (127, true, 35), (128, true, 35), (131, true, 70), (135, true, 42), (136, true, 42), (137, true, 21), (138, true, 7), (139, true, 77), (152, true, 10), (153, true, 20), (154, true, 10), (155, true, 10), (156, true, 10), (169, true, 60), (177, true, 60), (187, true, 60), (192, true, 60), (196, true, 25), (197, true, 10), (199, true, 70), (200, true, 70), (201, true, 70), (204, true, 70), (205, true, 70), (206, true, 70), (211, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R255J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

