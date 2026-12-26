import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse9

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse9)
    (cert := [(4, true, 7), (5, true, 20), (6, true, 20), (8, true, 20), (9, true, 13), (12, true, 20), (13, true, 20), (16, true, 20), (19, true, 7), (21, true, 7), (25, true, 10), (26, true, 10), (28, true, 10), (30, true, 7), (34, true, 7), (35, true, 6), (37, true, 1), (41, true, 5), (42, true, 2), (44, true, 13), (45, true, 20), (47, true, 20), (48, true, 20), (52, true, 20), (53, true, 20), (54, true, 20), (55, true, 7), (60, true, 10), (61, true, 10), (62, true, 10), (69, true, 7), (72, true, 7), (74, true, 7), (79, true, 7), (83, true, 10), (85, true, 10), (86, true, 10), (88, true, 6), (90, true, 1), (92, true, 7), (95, true, 7), (98, true, 6), (100, true, 1), (101, true, 7), (102, true, 13), (103, true, 10), (106, true, 7), (110, true, 20), (113, true, 10), (116, true, 10), (117, true, 20), (121, true, 7), (125, true, 7), (130, true, 7), (134, true, 6), (135, true, 1), (138, true, 3), (140, true, 4), (144, true, 7), (145, true, 3), (146, true, 20), (147, true, 20), (149, true, 20), (150, true, 20), (151, true, 20), (153, true, 13), (156, true, 20), (157, true, 20), (158, true, 20), (160, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse9)
    (cert := [(0, true, 42), (1, true, 42), (3, true, 42), (9, true, 21), (11, true, 42), (13, true, 42), (14, true, 21), (17, true, 42), (18, true, 11), (19, true, 5), (22, true, 16), (23, true, 21), (27, true, 21), (29, true, 21), (30, true, 16), (32, true, 16), (38, true, 16), (41, true, 10), (42, true, 6), (44, true, 42), (45, true, 42), (47, true, 42), (49, true, 42), (50, true, 42), (51, true, 42), (57, true, 16), (60, true, 21), (61, true, 21), (63, true, 21), (69, true, 16), (70, true, 15), (73, true, 1), (75, true, 10), (76, true, 6), (79, true, 16), (83, true, 21), (85, true, 21), (86, true, 21), (90, true, 16), (91, true, 11), (92, true, 5), (96, true, 10), (97, true, 6), (100, true, 16), (102, true, 42), (104, true, 21), (106, true, 16), (109, true, 21), (112, true, 42), (115, true, 42), (117, true, 21), (121, true, 12), (122, true, 4), (126, true, 16), (128, true, 3), (131, true, 13), (132, true, 16), (137, true, 16), (144, true, 16), (145, true, 5), (146, true, 42), (148, true, 42), (149, true, 42), (150, true, 42), (151, true, 42), (153, true, 42), (156, true, 42), (158, true, 42), (159, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse9)
    (cert := [(2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (10, true, 22), (15, true, 22), (16, true, 22), (17, true, 22), (19, true, 16), (22, true, 16), (24, true, 11), (26, true, 11), (29, true, 11), (30, true, 10), (31, true, 6), (32, true, 8), (33, true, 8), (35, true, 2), (36, true, 14), (39, true, 6), (40, true, 4), (43, true, 6), (44, true, 22), (46, true, 182), (56, true, 16), (58, true, 11), (61, true, 11), (63, true, 11), (64, true, 22), (65, true, 22), (66, true, 22), (68, true, 16), (71, true, 16), (76, true, 16), (78, true, 16), (81, true, 11), (85, true, 11), (86, true, 11), (89, true, 16), (93, true, 16), (95, true, 16), (99, true, 16), (101, true, 11), (103, true, 11), (105, true, 11), (108, true, 16), (110, true, 22), (112, true, 11), (115, true, 22), (117, true, 11), (120, true, 16), (124, true, 16), (127, true, 4), (129, true, 6), (131, true, 6), (133, true, 16), (139, true, 16), (143, true, 5), (144, true, 6), (148, true, 22), (149, true, 22), (150, true, 22), (151, true, 22), (153, true, 22), (155, true, 66), (156, false, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse9)
    (cert := [(2, true, 42), (3, true, 42), (5, true, 42), (6, true, 42), (7, true, 30), (13, true, 12), (16, true, 42), (17, true, 42), (19, true, 16), (20, true, 6), (22, true, 10), (24, true, 27), (26, true, 15), (27, true, 12), (29, true, 27), (30, true, 16), (32, true, 10), (33, true, 6), (36, true, 16), (39, true, 2), (40, true, 14), (44, true, 42), (47, true, 42), (57, true, 16), (59, true, 27), (61, true, 27), (63, true, 27), (64, true, 42), (65, true, 42), (66, true, 42), (67, true, 16), (70, true, 16), (74, true, 10), (76, true, 6), (77, true, 2), (80, true, 14), (81, true, 12), (82, true, 15), (84, true, 9), (85, true, 18), (86, true, 15), (87, true, 12), (90, true, 16), (94, true, 16), (95, true, 16), (100, true, 16), (101, true, 42), (102, true, 3), (103, true, 24), (107, true, 16), (110, true, 21), (111, true, 30), (112, true, 18), (114, true, 12), (115, true, 42), (117, true, 3), (118, true, 24), (119, true, 12), (120, true, 16), (123, true, 6), (126, true, 10), (129, true, 16), (134, true, 10), (136, true, 6), (139, true, 16), (141, true, 1), (142, true, 5), (144, true, 15), (148, true, 42), (149, true, 42), (150, true, 42), (151, true, 42), (153, true, 42), (155, true, 126), (156, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

