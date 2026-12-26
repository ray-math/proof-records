import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T4R127J101T4Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse3)
    (cert := [(0, true, 182), (2, true, 182), (3, true, 182), (4, true, 26), (8, true, 156), (9, true, 182), (10, true, 182), (11, true, 182), (12, true, 182), (14, true, 182), (16, true, 182), (17, true, 182), (18, true, 56), (19, true, 56), (20, true, 104), (24, true, 104), (26, true, 104), (27, true, 14), (28, true, 42), (29, true, 56), (30, true, 56), (31, true, 56), (33, true, 70), (34, true, 28), (36, true, 14), (37, true, 126), (38, true, 182), (39, true, 182), (40, true, 182), (41, true, 2058), (43, true, 56), (49, true, 104), (50, true, 26), (51, true, 78), (52, true, 78), (53, true, 26), (54, true, 56), (55, true, 56), (56, true, 56), (57, true, 56), (61, true, 238), (63, true, 104), (65, true, 104), (67, true, 104), (69, true, 56), (70, true, 56), (71, true, 56), (72, true, 56), (76, true, 238), (77, true, 78), (78, true, 182), (80, true, 26), (81, true, 56), (82, true, 156), (83, true, 78), (87, true, 52), (91, true, 26), (92, true, 182), (93, true, 78), (95, true, 26), (96, true, 26), (97, true, 56), (98, true, 56), (99, true, 182), (100, true, 56), (103, true, 56), (104, true, 56), (108, true, 238), (109, true, 56), (124, true, 238), (125, true, 13), (126, true, 56), (127, true, 22), (130, true, 182), (131, true, 182), (132, true, 182), (133, true, 182), (135, false, 238), (137, true, 546), (138, false, 2058)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse3)
    (cert := [(0, true, 14), (3, true, 14), (4, true, 10), (6, true, 14), (7, true, 14), (8, true, 4), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (15, true, 14), (20, true, 12), (24, true, 12), (25, true, 12), (32, true, 14), (38, true, 42), (39, true, 14), (40, true, 14), (42, true, 14), (44, true, 28), (47, true, 2), (48, true, 10), (50, true, 10), (51, true, 2), (52, true, 12), (58, true, 14), (63, true, 12), (65, true, 12), (66, true, 8), (67, true, 2), (68, true, 2), (73, true, 14), (78, true, 14), (80, true, 12), (86, true, 26), (88, true, 4), (89, true, 4), (90, true, 2), (92, true, 2), (93, true, 6), (94, true, 14), (95, true, 4), (96, true, 10), (101, true, 14), (105, true, 14), (122, true, 14), (125, true, 5), (127, true, 2), (129, true, 14), (130, true, 14), (133, true, 14), (135, false, 14), (137, true, 70), (138, true, 14), (139, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse3)
    (cert := [(0, true, 14), (3, true, 14), (4, true, 4), (6, true, 14), (7, true, 14), (8, true, 10), (10, true, 14), (11, true, 14), (12, true, 14), (15, true, 7), (20, true, 6), (22, true, 3), (23, true, 4), (24, true, 5), (25, true, 9), (35, true, 7), (36, true, 7), (38, true, 14), (39, true, 14), (40, true, 14), (42, true, 14), (45, true, 14), (46, true, 14), (48, true, 9), (50, true, 9), (52, true, 9), (60, true, 14), (63, true, 9), (64, true, 9), (66, true, 4), (67, true, 5), (75, true, 14), (77, true, 8), (78, true, 14), (79, true, 1), (82, true, 1), (84, true, 14), (85, true, 3), (87, true, 5), (88, true, 4), (92, true, 5), (93, true, 10), (94, true, 8), (96, true, 4), (101, true, 14), (106, true, 14), (122, true, 14), (125, true, 2), (127, true, 5), (129, true, 14), (130, true, 14), (133, true, 14), (135, false, 14), (137, true, 42), (138, true, 14), (139, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse3)
    (cert := [(0, true, 4), (1, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (11, true, 4), (12, true, 4), (21, true, 2), (24, true, 2), (26, true, 2), (33, true, 2), (48, true, 2), (51, true, 2), (52, true, 2), (59, true, 2), (62, true, 2), (64, true, 2), (67, true, 2), (74, true, 2), (77, true, 4), (78, true, 2), (82, true, 4), (84, true, 2), (92, true, 4), (93, true, 2), (102, true, 2), (107, true, 2), (110, true, 4), (111, true, 4), (112, true, 4), (113, true, 4), (114, true, 4), (115, true, 4), (116, true, 4), (117, true, 4), (118, true, 4), (119, true, 4), (120, true, 4), (121, true, 4), (123, true, 2), (127, true, 1), (128, true, 1), (129, true, 4), (130, true, 4), (133, true, 4), (134, true, 4), (135, true, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

