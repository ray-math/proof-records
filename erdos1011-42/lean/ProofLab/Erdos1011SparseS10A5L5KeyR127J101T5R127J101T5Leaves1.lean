import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T5R127J101T5Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse1)
    (cert := [(1, true, 28), (2, true, 28), (3, true, 28), (5, true, 28), (6, true, 16), (9, true, 12), (13, true, 28), (14, true, 28), (16, true, 12), (18, true, 8), (20, true, 4), (21, true, 20), (22, true, 20), (23, true, 4), (24, true, 16), (27, true, 12), (30, true, 4), (32, true, 8), (34, true, 12), (36, true, 12), (40, true, 28), (42, true, 28), (46, true, 28), (50, true, 12), (51, true, 4), (52, true, 16), (54, true, 8), (56, true, 12), (58, true, 20), (63, true, 12), (65, true, 8), (68, true, 4), (69, true, 8), (73, true, 4), (77, true, 12), (78, true, 8), (79, true, 12), (80, true, 16), (82, true, 4), (83, true, 12), (84, true, 8), (89, true, 12), (93, true, 12), (96, true, 12), (102, true, 12), (104, true, 24), (105, true, 8), (106, true, 16), (108, true, 12), (113, true, 12), (114, true, 16), (115, true, 20), (116, true, 12), (117, true, 24), (120, true, 24), (121, true, 12), (122, true, 12), (125, true, 4), (127, true, 4), (128, true, 4), (131, true, 12), (134, true, 12), (136, true, 12), (138, true, 6), (139, true, 3), (140, true, 5), (143, true, 28), (144, true, 28), (145, true, 28), (146, true, 28), (149, true, 28), (150, true, 28), (151, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (9, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (19, true, 2), (21, true, 1), (22, true, 1), (23, true, 1), (26, true, 2), (30, true, 2), (35, true, 2), (38, true, 2), (39, true, 20), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 2), (53, true, 1), (56, true, 1), (57, true, 1), (61, true, 2), (66, true, 2), (70, true, 2), (76, true, 2), (78, true, 1), (82, true, 1), (83, true, 1), (86, true, 2), (91, true, 2), (95, true, 2), (99, true, 2), (104, true, 2), (107, true, 1), (109, true, 2), (112, true, 1), (113, true, 2), (118, true, 1), (119, true, 2), (123, true, 2), (126, true, 2), (130, true, 2), (135, true, 2), (136, true, 2), (139, true, 1), (143, true, 2), (144, true, 2), (145, true, 2), (146, true, 2), (148, true, 6), (149, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse1)
    (cert := [(3, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (17, true, 20), (18, true, 20), (21, true, 11), (22, true, 11), (24, true, 11), (26, true, 16), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 6), (32, true, 2), (33, true, 10), (34, true, 20), (37, true, 20), (40, true, 22), (41, true, 200), (43, true, 22), (44, true, 22), (45, true, 22), (48, true, 20), (51, true, 11), (56, true, 11), (59, true, 11), (62, true, 20), (67, true, 20), (69, true, 14), (71, true, 4), (72, true, 2), (74, true, 20), (78, true, 11), (80, true, 11), (85, true, 11), (88, true, 20), (92, true, 20), (97, true, 18), (98, true, 2), (100, true, 20), (104, true, 11), (105, true, 11), (107, true, 11), (111, true, 20), (112, true, 11), (113, true, 11), (115, true, 11), (117, true, 22), (118, true, 11), (124, true, 20), (126, true, 20), (129, true, 8), (132, true, 12), (133, true, 20), (137, true, 20), (139, true, 10), (140, true, 1), (141, true, 22), (142, true, 22), (145, true, 22), (146, true, 22), (148, true, 66), (149, true, 22), (150, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse1)
    (cert := [(3, true, 14), (5, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 7), (11, true, 7), (13, true, 14), (14, true, 14), (17, true, 6), (18, true, 6), (21, true, 7), (22, true, 7), (24, true, 7), (25, true, 1), (26, true, 3), (28, true, 2), (33, true, 6), (34, true, 6), (37, true, 6), (40, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 14), (49, true, 6), (53, true, 7), (55, true, 7), (59, true, 7), (60, true, 3), (64, true, 3), (68, true, 6), (69, true, 6), (75, true, 6), (78, true, 7), (81, true, 7), (85, true, 7), (87, true, 1), (90, true, 5), (93, true, 6), (94, true, 6), (101, true, 2), (103, true, 4), (104, true, 14), (107, true, 7), (108, true, 2), (110, true, 4), (113, true, 7), (115, true, 14), (117, true, 14), (118, true, 7), (124, true, 6), (128, true, 6), (129, true, 4), (132, true, 2), (134, true, 2), (135, true, 4), (137, true, 6), (139, true, 3), (140, true, 4), (141, true, 14), (142, true, 14), (145, true, 14), (146, true, 14), (148, true, 42), (149, true, 14), (150, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

