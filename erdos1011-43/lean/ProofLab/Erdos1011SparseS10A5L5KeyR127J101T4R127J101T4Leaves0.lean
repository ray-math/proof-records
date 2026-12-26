import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (18, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 2), (32, true, 1), (35, true, 1), (37, true, 1), (38, true, 2), (42, true, 2), (50, true, 2), (53, true, 2), (55, true, 14), (56, true, 6), (58, true, 6), (59, true, 2), (64, true, 1), (66, true, 1), (68, true, 1), (70, true, 2), (71, true, 2), (75, true, 2), (76, true, 2), (78, true, 1), (79, true, 1), (81, true, 1), (83, true, 2), (85, true, 2), (89, true, 2), (91, true, 2), (93, true, 1), (94, true, 2), (96, true, 2), (98, true, 2), (101, true, 1), (103, true, 2), (107, true, 1), (108, true, 2), (110, true, 2), (112, true, 2), (115, true, 2), (117, true, 2), (118, true, 1), (120, true, 2), (121, true, 2), (124, true, 2), (125, true, 2), (127, true, 6), (131, false, 14), (132, false, 6), (135, false, 6), (136, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse0)
    (cert := [(2, true, 6), (3, true, 6), (5, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 5), (25, true, 5), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 3), (35, true, 3), (36, true, 3), (39, true, 4), (40, true, 1), (41, true, 1), (42, true, 2), (44, true, 2), (50, true, 1), (52, true, 4), (53, true, 5), (56, true, 56), (58, true, 7), (60, true, 5), (64, true, 3), (65, true, 3), (68, true, 3), (70, true, 5), (72, true, 5), (74, true, 1), (75, true, 4), (76, true, 5), (78, true, 3), (80, true, 3), (81, true, 3), (84, true, 5), (86, true, 5), (88, true, 5), (90, true, 5), (93, true, 3), (94, true, 6), (97, true, 5), (98, true, 3), (99, true, 3), (101, true, 3), (103, true, 3), (105, true, 3), (106, true, 3), (109, true, 5), (110, true, 5), (113, true, 5), (114, true, 5), (116, true, 1), (117, true, 4), (118, true, 2), (119, true, 1), (122, true, 6), (123, true, 6), (124, true, 6), (125, true, 6), (128, true, 24), (132, false, 56), (135, false, 7), (137, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse0)
    (cert := [(3, true, 2), (4, true, 1), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (26, true, 2), (33, true, 1), (34, true, 1), (36, true, 1), (38, true, 2), (43, true, 2), (45, true, 1), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (53, true, 2), (55, true, 9), (56, true, 2), (58, true, 12), (61, true, 2), (63, true, 1), (65, true, 1), (69, true, 1), (70, true, 2), (73, true, 2), (74, true, 2), (77, true, 2), (78, true, 1), (79, true, 1), (82, true, 1), (83, true, 2), (85, true, 2), (89, true, 2), (90, true, 2), (93, true, 2), (94, true, 1), (96, true, 2), (99, true, 1), (100, true, 2), (104, true, 2), (106, true, 1), (108, true, 2), (111, true, 2), (113, true, 2), (115, true, 2), (117, true, 2), (118, true, 1), (120, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (129, true, 9), (131, false, 9), (132, false, 2), (135, false, 12), (138, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse0)
    (cert := [(2, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (27, true, 2), (32, true, 1), (34, true, 1), (37, true, 1), (39, true, 2), (41, true, 2), (51, true, 2), (54, true, 2), (55, true, 6), (56, true, 14), (57, true, 2), (58, true, 4), (60, true, 2), (62, true, 1), (65, true, 1), (67, true, 1), (70, true, 2), (72, true, 2), (75, true, 2), (76, true, 2), (78, true, 1), (79, true, 1), (82, true, 1), (84, true, 2), (87, true, 2), (88, true, 2), (92, true, 2), (94, true, 2), (95, true, 1), (96, true, 2), (99, true, 1), (102, true, 2), (103, true, 1), (104, true, 2), (108, true, 2), (111, true, 2), (112, true, 2), (114, true, 2), (116, true, 2), (118, true, 1), (121, true, 2), (122, true, 2), (124, true, 2), (125, true, 2), (126, true, 6), (131, false, 6), (132, false, 14), (133, false, 2), (135, false, 4), (139, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t4_sparse0_subset r hr

