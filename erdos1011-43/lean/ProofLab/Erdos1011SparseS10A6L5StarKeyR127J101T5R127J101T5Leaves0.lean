import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse0)
    (cert := [(0, true, 39), (1, true, 39), (2, true, 39), (8, true, 39), (9, true, 39), (11, true, 39), (12, true, 39), (13, true, 13), (15, true, 39), (17, true, 39), (18, true, 39), (19, true, 39), (20, true, 39), (21, true, 10), (23, true, 10), (24, true, 26), (26, true, 13), (27, true, 13), (28, true, 26), (31, true, 10), (33, true, 10), (35, true, 10), (37, true, 10), (39, true, 29), (40, true, 29), (41, true, 4), (42, true, 39), (43, true, 488), (55, true, 10), (56, true, 13), (57, true, 13), (58, true, 26), (61, true, 26), (62, true, 10), (66, true, 10), (70, true, 10), (72, true, 10), (76, true, 62), (78, true, 26), (80, true, 26), (83, true, 26), (85, true, 10), (88, true, 10), (91, true, 10), (94, true, 10), (99, true, 62), (101, true, 39), (103, true, 39), (105, true, 5), (106, true, 5), (108, true, 26), (110, true, 13), (112, true, 39), (114, true, 13), (115, true, 39), (116, true, 26), (120, true, 10), (123, true, 10), (126, true, 9), (127, true, 24), (129, true, 29), (132, true, 10), (135, true, 10), (139, true, 62), (141, true, 10), (146, true, 62), (151, true, 62), (154, true, 10), (155, true, 16), (156, true, 39), (158, true, 39), (159, true, 39), (160, true, 39), (161, true, 39), (165, false, 39), (168, false, 488)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (8, true, 3), (9, true, 3), (11, true, 3), (12, true, 3), (13, true, 1), (14, true, 1), (18, true, 3), (19, true, 2), (21, true, 1), (22, true, 1), (25, true, 2), (26, true, 1), (27, true, 1), (28, true, 2), (31, true, 1), (33, true, 1), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 1), (40, true, 2), (42, true, 3), (44, true, 38), (45, true, 35), (53, true, 1), (56, true, 2), (58, true, 2), (61, true, 2), (62, true, 1), (64, true, 1), (68, true, 1), (71, true, 1), (73, true, 5), (79, true, 2), (80, true, 2), (83, true, 2), (84, true, 1), (86, true, 1), (90, true, 1), (92, true, 1), (95, true, 5), (100, true, 1), (101, true, 3), (102, true, 1), (103, true, 1), (105, true, 1), (108, true, 2), (110, true, 1), (111, true, 2), (112, true, 1), (114, true, 1), (115, true, 3), (116, true, 2), (121, true, 1), (125, true, 1), (127, true, 5), (131, true, 1), (133, true, 1), (136, true, 5), (140, true, 1), (144, true, 5), (148, true, 2), (150, true, 3), (154, true, 1), (155, true, 1), (156, true, 3), (157, true, 35), (158, true, 3), (159, true, 3), (160, true, 3), (161, true, 3), (165, false, 3), (167, false, 35), (168, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (11, true, 2), (12, true, 6), (14, true, 1), (16, true, 2), (24, true, 2), (26, true, 2), (29, true, 2), (39, true, 2), (46, true, 2), (47, true, 10), (49, true, 4), (50, true, 4), (57, true, 2), (58, true, 2), (61, true, 2), (74, true, 1), (75, true, 1), (77, true, 2), (80, true, 2), (83, true, 2), (96, true, 1), (98, true, 1), (103, true, 2), (104, true, 2), (110, true, 4), (113, true, 2), (114, true, 2), (116, true, 2), (119, true, 2), (128, true, 2), (137, true, 1), (138, true, 1), (142, true, 2), (147, true, 1), (149, true, 1), (152, true, 1), (156, true, 2), (159, true, 2), (160, true, 2), (167, true, 12), (168, false, 4), (171, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse0)
    (cert := [(0, true, 26), (2, true, 26), (4, true, 26), (5, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (18, true, 26), (19, true, 26), (21, true, 8), (23, true, 8), (25, true, 13), (27, true, 13), (28, true, 13), (30, true, 6), (32, true, 2), (34, true, 8), (36, true, 8), (37, true, 8), (39, true, 8), (40, true, 26), (42, true, 26), (46, true, 26), (48, true, 276), (51, true, 52), (52, true, 302), (54, true, 8), (56, true, 13), (59, true, 13), (60, true, 13), (63, true, 8), (65, true, 8), (67, true, 6), (69, true, 2), (71, true, 8), (74, true, 34), (79, true, 13), (81, true, 13), (82, true, 13), (85, true, 8), (87, true, 8), (89, true, 8), (93, true, 8), (97, true, 34), (100, true, 13), (101, true, 26), (107, true, 8), (108, true, 26), (109, true, 13), (115, true, 13), (117, true, 13), (118, true, 13), (122, true, 8), (124, true, 8), (129, true, 34), (130, true, 8), (134, true, 8), (137, true, 34), (140, true, 8), (142, true, 6), (143, true, 2), (145, true, 26), (148, true, 34), (153, true, 4), (155, true, 9), (156, true, 26), (158, true, 26), (159, true, 302), (160, true, 26), (165, false, 26), (167, true, 26), (171, true, 354), (172, false, 276)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

