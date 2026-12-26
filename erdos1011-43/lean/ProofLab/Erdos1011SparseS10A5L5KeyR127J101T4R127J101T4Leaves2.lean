import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse2)
    (cert := [(1, true, 3), (4, true, 3), (8, true, 3), (14, true, 3), (17, true, 3), (18, true, 3), (21, true, 3), (22, true, 1), (23, true, 3), (24, true, 3), (26, true, 1), (29, true, 6), (30, true, 6), (32, true, 3), (33, true, 3), (38, true, 2), (39, true, 2), (40, true, 3), (43, true, 1), (44, true, 3), (45, true, 1), (48, true, 3), (49, true, 1), (50, true, 1), (51, true, 29), (52, true, 24), (54, true, 5), (55, true, 13), (57, true, 4), (62, true, 5), (63, true, 1), (66, true, 6), (68, true, 6), (71, true, 4), (74, true, 4), (77, true, 4), (78, true, 4), (81, true, 6), (85, true, 6), (86, true, 6), (88, true, 4), (90, true, 4), (93, true, 4), (94, true, 4), (96, true, 2), (97, true, 7), (99, true, 1), (100, true, 1), (101, true, 1), (103, true, 4), (106, true, 5), (107, true, 7), (110, true, 4), (111, true, 7), (113, true, 1), (114, true, 2), (118, true, 12), (121, true, 3), (122, true, 3), (123, true, 4), (125, true, 4), (128, true, 4), (129, true, 4), (131, true, 4), (132, true, 1), (133, true, 2), (135, true, 3), (138, true, 3), (139, true, 3), (140, true, 3), (142, false, 1), (143, false, 29), (144, false, 5), (146, false, 13), (155, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse2)
    (cert := [(21, true, 10), (27, true, 3), (28, true, 3), (29, true, 4), (30, true, 5), (31, true, 5), (32, true, 3), (33, true, 3), (34, true, 4), (35, true, 3), (36, true, 3), (53, true, 10), (59, true, 100), (64, true, 10), (66, true, 10), (69, true, 10), (81, true, 10), (84, true, 5), (85, true, 5), (86, true, 10), (100, true, 20), (104, true, 5), (108, true, 25), (115, true, 10), (120, true, 20), (121, true, 10), (134, true, 5), (145, false, 10), (156, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse2)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 72), (5, true, 10), (7, true, 10), (8, true, 8), (9, true, 10), (12, true, 2), (13, true, 10), (14, true, 10), (17, true, 10), (18, true, 10), (23, true, 8), (24, true, 2), (26, true, 6), (27, true, 10), (30, true, 10), (33, true, 10), (39, true, 8), (41, true, 8), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 8), (50, true, 82), (54, true, 70), (58, true, 8), (60, true, 52), (61, true, 62), (66, true, 10), (67, true, 10), (72, true, 8), (74, true, 8), (76, true, 8), (79, true, 8), (80, true, 10), (84, true, 10), (86, true, 10), (88, true, 8), (89, true, 4), (90, true, 2), (91, true, 2), (92, true, 8), (95, true, 8), (96, true, 20), (102, true, 8), (106, true, 10), (109, true, 10), (112, true, 10), (119, true, 10), (120, true, 10), (121, true, 10), (124, true, 8), (126, true, 8), (127, true, 8), (129, true, 8), (131, true, 8), (132, true, 3), (133, true, 2), (135, true, 10), (136, true, 10), (137, true, 2), (138, true, 10), (139, true, 10), (142, false, 82), (144, false, 70), (156, true, 52), (157, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse2)
    (cert := [(0, true, 10), (6, true, 10), (7, true, 10), (8, true, 8), (10, true, 2), (11, true, 10), (14, true, 10), (15, true, 10), (16, true, 72), (17, true, 8), (19, true, 2), (20, true, 10), (23, true, 8), (24, true, 2), (25, true, 6), (27, true, 10), (30, true, 10), (33, true, 2), (34, true, 8), (37, true, 8), (42, true, 8), (44, true, 2), (45, true, 4), (46, true, 2), (49, true, 8), (50, true, 52), (51, true, 62), (53, true, 12), (54, true, 38), (56, true, 8), (60, true, 72), (63, true, 14), (65, true, 62), (68, true, 10), (70, true, 8), (73, true, 8), (75, true, 8), (79, true, 8), (82, true, 10), (83, true, 10), (86, true, 10), (87, true, 8), (89, true, 8), (92, true, 8), (95, true, 8), (97, true, 10), (98, true, 8), (99, true, 2), (102, true, 8), (105, true, 20), (113, true, 10), (116, true, 10), (117, true, 8), (118, true, 2), (121, true, 10), (124, true, 8), (126, true, 8), (127, true, 6), (128, true, 2), (130, true, 8), (131, true, 8), (132, true, 3), (133, true, 2), (135, true, 10), (136, true, 10), (137, true, 2), (138, true, 10), (139, true, 10), (140, true, 10), (142, false, 52), (143, false, 62), (144, false, 38), (145, false, 12), (156, true, 72), (157, true, 4), (158, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

