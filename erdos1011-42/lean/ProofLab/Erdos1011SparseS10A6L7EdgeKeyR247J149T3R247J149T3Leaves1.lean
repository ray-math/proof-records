import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T3R247J149T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse1)
    (cert := [(0, true, 33), (2, true, 3), (5, true, 33), (6, true, 24), (7, true, 27), (9, true, 9), (11, true, 3), (12, true, 33), (13, true, 8), (14, true, 3), (15, true, 33), (17, true, 30), (18, true, 30), (20, true, 33), (21, true, 33), (22, true, 33), (23, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (30, true, 3), (31, true, 3), (33, true, 3), (35, true, 3), (36, true, 3), (37, true, 15), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 12), (45, true, 3), (47, true, 15), (48, true, 3), (49, true, 3), (51, true, 3), (53, true, 10), (54, true, 3), (55, true, 3), (57, true, 3), (58, true, 3), (61, true, 3), (68, true, 20), (69, true, 57), (70, true, 3), (71, true, 15), (72, true, 30), (73, true, 3), (74, true, 3), (75, true, 27), (78, true, 3), (81, true, 15), (82, true, 3), (83, true, 33), (84, true, 15), (86, true, 3), (88, true, 3), (89, true, 3), (90, true, 10), (93, true, 3), (95, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 15), (102, true, 3), (104, true, 15), (106, true, 30), (107, true, 3), (109, true, 10), (112, true, 15), (113, true, 3), (114, true, 3), (116, true, 3), (119, true, 18), (120, true, 27), (121, true, 3), (122, true, 15), (124, true, 15), (125, true, 27), (126, true, 3), (128, true, 3), (132, true, 10), (135, true, 13), (138, true, 10), (140, true, 3), (142, true, 10), (144, true, 30), (147, true, 10), (149, true, 3), (150, true, 3), (152, true, 3), (154, true, 3), (156, true, 3), (157, true, 5), (158, true, 10), (160, true, 33), (161, true, 27), (162, true, 22), (163, true, 30), (164, true, 30), (165, true, 3), (167, true, 20), (168, false, 30), (169, true, 33), (170, true, 57), (171, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse1)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (7, true, 14), (9, true, 14), (12, true, 14), (15, true, 14), (16, true, 8), (17, true, 14), (18, true, 14), (20, true, 14), (21, true, 14), (22, true, 14), (37, true, 7), (44, true, 7), (47, true, 7), (52, true, 6), (68, true, 14), (71, true, 7), (76, true, 14), (77, true, 14), (81, true, 7), (85, true, 7), (92, true, 6), (100, true, 7), (104, true, 7), (105, true, 14), (109, true, 6), (111, true, 7), (118, true, 14), (120, true, 7), (122, true, 7), (124, true, 14), (127, true, 7), (130, true, 6), (135, true, 6), (136, true, 2), (139, true, 4), (142, true, 2), (143, true, 4), (146, true, 8), (147, true, 12), (157, true, 3), (158, true, 4), (162, true, 14), (163, true, 6), (167, true, 14), (168, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse1)
    (cert := [(0, true, 3), (1, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (12, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (38, true, 1), (43, true, 1), (46, true, 1), (52, true, 3), (53, true, 3), (64, true, 3), (67, true, 33), (71, true, 1), (81, true, 1), (84, true, 1), (90, true, 6), (101, true, 1), (103, true, 3), (104, true, 1), (106, true, 3), (108, true, 6), (112, true, 1), (117, true, 3), (119, true, 3), (120, true, 1), (122, true, 1), (124, true, 2), (126, true, 2), (127, true, 3), (131, true, 6), (134, true, 3), (135, true, 3), (137, true, 6), (141, true, 3), (143, true, 3), (145, true, 12), (157, true, 1), (159, true, 2), (161, true, 3), (163, true, 3), (166, true, 3), (167, false, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t3_sparse1)
    (cert := [(0, true, 808), (5, true, 808), (6, true, 76), (9, true, 338), (10, true, 394), (12, true, 808), (15, true, 808), (17, true, 714), (20, true, 808), (21, true, 808), (22, true, 808), (24, true, 94), (25, true, 56), (26, true, 38), (27, true, 94), (29, true, 94), (30, true, 94), (32, true, 94), (34, true, 94), (35, true, 94), (36, true, 94), (38, true, 357), (39, true, 94), (40, true, 94), (41, true, 94), (42, true, 94), (43, true, 357), (45, true, 94), (47, true, 357), (48, true, 94), (50, true, 94), (51, true, 94), (52, true, 204), (54, true, 94), (56, true, 94), (57, true, 94), (58, true, 2), (59, true, 92), (60, true, 38), (61, true, 56), (62, true, 714), (63, true, 714), (64, true, 714), (65, true, 808), (66, true, 188), (68, true, 714), (70, true, 94), (71, true, 357), (73, true, 94), (74, true, 94), (76, true, 94), (79, true, 94), (80, true, 357), (82, true, 94), (84, true, 357), (87, true, 94), (88, true, 94), (89, true, 94), (91, true, 102), (92, true, 102), (94, true, 94), (96, true, 94), (97, true, 94), (98, true, 94), (99, true, 94), (101, true, 357), (102, true, 94), (103, true, 714), (106, true, 357), (107, true, 94), (110, true, 204), (112, true, 357), (113, true, 94), (114, true, 94), (115, true, 56), (116, true, 38), (119, true, 714), (120, true, 357), (121, true, 94), (122, true, 263), (123, true, 94), (124, true, 357), (127, true, 714), (129, true, 94), (133, true, 204), (135, true, 298), (139, true, 204), (140, true, 94), (141, true, 204), (144, true, 510), (148, true, 408), (149, true, 94), (151, true, 94), (152, true, 36), (153, true, 58), (155, true, 94), (156, true, 94), (157, true, 102), (158, true, 255), (160, true, 808), (161, true, 714), (162, true, 714), (163, true, 714), (164, true, 714), (165, true, 94), (166, true, 3138), (167, true, 714)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

