import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T6R127J101T6Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t6_sparse0)
    (cert := [(0, true, 18), (3, true, 18), (5, true, 18), (7, true, 18), (8, true, 18), (10, true, 18), (12, true, 18), (14, true, 18), (15, true, 18), (16, true, 2), (18, true, 18), (19, true, 18), (22, true, 10), (23, true, 8), (24, true, 2), (26, true, 8), (27, true, 2), (28, true, 18), (32, true, 18), (33, true, 18), (36, true, 18), (41, true, 198), (45, true, 18), (50, true, 10), (51, true, 2), (53, true, 8), (54, true, 10), (56, true, 18), (66, true, 18), (68, true, 18), (70, true, 18), (74, true, 10), (75, true, 10), (78, true, 10), (79, true, 18), (84, true, 18), (87, true, 18), (93, true, 18), (95, true, 8), (96, true, 18), (98, true, 4), (101, true, 18), (105, true, 16), (107, true, 10), (108, true, 4), (109, true, 18), (111, true, 8), (114, true, 4), (117, true, 18), (120, true, 18), (124, true, 18), (130, true, 18), (132, true, 18), (135, true, 9), (136, true, 1), (137, true, 18), (138, true, 18), (141, true, 18), (142, true, 18), (149, false, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t6_sparse0)
    (cert := [(1, true, 99), (2, true, 99), (4, true, 99), (9, true, 99), (10, true, 99), (12, true, 99), (13, true, 99), (14, true, 99), (15, true, 99), (16, true, 11), (17, true, 90), (19, true, 9), (20, true, 18), (21, true, 63), (22, true, 55), (23, true, 55), (25, true, 11), (26, true, 44), (29, true, 90), (30, true, 90), (34, true, 81), (35, true, 9), (36, true, 9), (38, true, 81), (42, true, 99), (43, true, 999), (46, true, 90), (50, true, 55), (51, true, 55), (54, true, 55), (57, true, 90), (67, true, 90), (69, true, 90), (70, true, 90), (74, true, 55), (75, true, 11), (77, true, 44), (78, true, 55), (80, true, 90), (86, true, 90), (89, true, 27), (90, true, 36), (91, true, 27), (92, true, 90), (95, true, 44), (96, true, 99), (99, true, 22), (104, true, 90), (105, true, 44), (106, true, 33), (107, true, 88), (109, true, 88), (111, true, 44), (112, true, 11), (113, true, 22), (115, true, 90), (119, true, 90), (122, true, 9), (123, true, 9), (126, true, 72), (128, true, 90), (131, true, 18), (133, true, 72), (135, true, 45), (136, true, 10), (139, true, 99), (140, true, 99), (141, true, 99), (142, true, 99), (149, true, 99), (150, false, 999)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t6_sparse0)
    (cert := [(1, true, 21), (2, true, 21), (4, true, 21), (10, true, 21), (12, true, 21), (14, true, 21), (15, true, 21), (16, true, 7), (17, true, 10), (21, true, 10), (22, true, 14), (23, true, 14), (25, true, 7), (26, true, 7), (29, true, 10), (30, true, 10), (35, true, 10), (38, true, 2), (39, true, 8), (42, true, 21), (44, true, 21), (47, true, 10), (48, true, 7), (50, true, 7), (52, true, 14), (54, true, 14), (58, true, 10), (65, true, 10), (69, true, 10), (71, true, 10), (74, true, 14), (76, true, 7), (77, true, 7), (78, true, 14), (82, true, 10), (85, true, 10), (90, true, 1), (91, true, 9), (94, true, 10), (96, true, 21), (97, true, 21), (100, true, 8), (102, true, 1), (103, true, 1), (105, true, 21), (106, true, 7), (107, true, 14), (109, true, 14), (111, true, 7), (112, true, 7), (113, true, 14), (115, true, 3), (116, true, 4), (118, true, 3), (121, true, 10), (123, true, 7), (125, true, 1), (126, true, 2), (127, true, 10), (131, true, 9), (133, true, 1), (135, true, 5), (136, true, 9), (139, true, 21), (140, true, 21), (141, true, 21), (142, true, 21), (149, true, 21), (150, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t6_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t6_sparse0)
    (cert := [(4, true, 357), (6, true, 357), (8, true, 357), (11, true, 357), (12, true, 357), (15, true, 357), (16, true, 21), (17, true, 170), (21, true, 170), (22, true, 189), (24, true, 189), (25, true, 126), (27, true, 63), (29, true, 170), (31, true, 170), (35, true, 170), (37, true, 136), (39, true, 17), (40, true, 17), (45, true, 136), (47, true, 34), (48, true, 168), (49, true, 21), (53, true, 189), (54, true, 189), (55, true, 170), (59, true, 357), (60, true, 357), (61, true, 357), (62, true, 357), (63, true, 357), (64, true, 168), (65, true, 170), (68, true, 170), (72, true, 170), (73, true, 189), (75, true, 189), (78, true, 189), (81, true, 170), (83, true, 68), (86, true, 102), (88, true, 170), (94, true, 170), (96, true, 168), (97, true, 336), (98, true, 63), (100, true, 17), (102, true, 17), (103, true, 51), (104, true, 85), (106, true, 168), (107, true, 42), (108, true, 357), (109, true, 231), (110, true, 168), (111, true, 168), (116, true, 119), (117, true, 51), (119, true, 170), (123, true, 170), (129, true, 17), (130, true, 153), (134, true, 170), (135, true, 85), (136, true, 104), (137, true, 357), (138, true, 357), (139, true, 357), (141, true, 357), (142, true, 357), (148, true, 1953)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

