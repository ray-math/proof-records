import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR247J149T4R247J149T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t4_sparse0)
    (cert := [(0, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (7, true, 9), (11, true, 9), (14, true, 9), (16, true, 9), (19, true, 9), (20, true, 9), (21, true, 45), (22, true, 9), (23, true, 9), (34, true, 6), (36, true, 21), (41, true, 17), (43, true, 10), (45, true, 9), (46, true, 9), (47, true, 9), (66, true, 27), (71, true, 20), (72, true, 7), (75, true, 126), (78, true, 27), (89, true, 27), (92, true, 31), (93, true, 10), (94, true, 37), (96, true, 3), (101, true, 27), (107, true, 7), (110, true, 37), (111, true, 37), (113, true, 28), (114, true, 28), (116, true, 27), (120, true, 81), (135, true, 9), (136, true, 9), (137, true, 9), (138, true, 9), (139, true, 9), (140, true, 9), (147, true, 27), (152, true, 9), (155, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t4_sparse0)
    (cert := [(0, true, 12), (3, true, 12), (5, true, 12), (6, true, 10), (7, true, 12), (8, true, 12), (9, true, 12), (17, true, 10), (19, true, 12), (20, true, 12), (21, true, 18), (22, true, 12), (23, true, 12), (24, true, 10), (35, true, 2), (41, true, 2), (47, true, 2), (51, true, 12), (52, true, 12), (53, true, 6), (61, true, 174), (64, true, 2), (73, true, 2), (78, true, 2), (82, true, 30), (89, true, 2), (93, true, 8), (94, true, 12), (95, true, 12), (98, true, 30), (103, true, 2), (108, true, 10), (109, true, 12), (110, true, 10), (115, true, 2), (117, true, 12), (118, true, 2), (119, true, 8), (120, true, 10), (123, true, 30), (125, true, 12), (126, true, 6), (127, true, 12), (129, true, 30), (132, true, 12), (133, true, 6), (134, true, 12), (136, true, 60), (146, true, 2), (148, true, 13), (149, true, 12), (151, true, 12), (152, true, 12), (157, false, 174)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t4_sparse0)
    (cert := [(0, true, 224), (2, true, 42), (3, true, 84), (4, true, 42), (6, true, 224), (8, true, 70), (9, true, 196), (10, true, 112), (12, true, 14), (13, true, 224), (16, true, 14), (17, true, 224), (18, true, 62), (19, true, 210), (20, true, 210), (22, true, 224), (23, true, 224), (24, true, 224), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 14), (35, true, 105), (37, true, 14), (38, true, 14), (39, true, 14), (40, true, 14), (43, true, 105), (44, true, 14), (47, true, 105), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 60), (52, true, 60), (54, true, 14), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 14), (62, true, 210), (63, true, 14), (65, true, 105), (67, true, 14), (68, true, 14), (69, true, 14), (70, true, 14), (73, true, 105), (74, true, 14), (76, true, 28), (78, true, 105), (79, true, 14), (80, true, 14), (81, true, 14), (83, true, 120), (84, true, 14), (85, true, 14), (86, true, 14), (87, true, 14), (88, true, 14), (89, true, 105), (91, true, 14), (94, true, 105), (95, true, 210), (97, true, 14), (99, true, 120), (101, true, 105), (104, true, 14), (105, true, 14), (106, true, 14), (108, true, 210), (110, true, 105), (112, true, 14), (115, true, 105), (117, true, 210), (119, true, 14), (120, true, 91), (121, true, 14), (122, true, 120), (127, true, 134), (128, true, 30), (130, true, 90), (131, true, 14), (133, true, 120), (137, true, 30), (138, true, 210), (139, true, 90), (141, true, 14), (142, true, 14), (143, true, 14), (144, true, 14), (145, true, 14), (146, true, 60), (147, true, 45), (149, true, 182), (150, true, 126), (151, true, 210), (152, true, 148), (153, true, 210), (154, true, 14), (155, true, 28), (157, true, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R247J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 247 149 4 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R247J149t4_sparse0)
    (cert := [(0, true, 14), (1, true, 6), (3, true, 14), (4, true, 8), (5, true, 14), (6, true, 14), (8, true, 6), (9, true, 14), (10, true, 8), (13, true, 6), (14, true, 14), (15, true, 8), (17, true, 14), (19, true, 14), (20, true, 14), (22, true, 14), (23, true, 14), (24, true, 14), (36, true, 7), (42, true, 7), (47, true, 7), (51, true, 6), (59, true, 14), (60, true, 14), (65, true, 7), (72, true, 7), (77, true, 7), (82, true, 6), (90, true, 7), (93, true, 14), (96, true, 7), (98, true, 4), (100, true, 2), (102, true, 7), (109, true, 14), (110, true, 7), (115, true, 7), (117, true, 7), (120, true, 14), (124, true, 6), (125, true, 6), (130, true, 6), (132, true, 6), (135, true, 8), (136, true, 4), (140, true, 8), (146, true, 3), (147, true, 4), (152, true, 14), (156, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

