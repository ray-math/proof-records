import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse8)
    (cert := [(0, true, 20), (1, true, 20), (4, true, 7), (8, true, 20), (9, true, 7), (10, true, 13), (12, true, 13), (13, true, 20), (16, true, 20), (17, true, 20), (22, true, 7), (24, true, 7), (26, true, 20), (29, true, 16), (30, true, 4), (33, true, 20), (34, true, 7), (39, true, 7), (40, true, 7), (45, true, 7), (47, true, 20), (48, true, 93), (50, true, 20), (53, true, 20), (57, true, 7), (59, true, 20), (61, true, 20), (64, true, 20), (67, true, 2), (68, true, 5), (71, true, 7), (73, true, 7), (76, true, 7), (80, true, 20), (82, true, 8), (83, true, 4), (84, true, 8), (85, true, 20), (88, true, 7), (91, true, 7), (93, true, 7), (96, true, 7), (100, true, 40), (105, true, 6), (106, true, 1), (108, true, 4), (109, true, 24), (112, true, 20), (113, true, 20), (117, true, 20), (120, true, 4), (121, true, 16), (123, true, 20), (124, true, 6), (125, true, 1), (127, true, 7), (129, true, 4), (132, true, 3), (134, true, 4), (135, true, 3), (137, true, 5), (138, true, 2), (142, true, 7), (143, true, 3), (147, true, 20), (148, true, 20), (150, true, 13), (151, true, 20), (152, true, 20), (154, true, 20), (157, true, 20), (158, true, 20), (159, false, 93)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse8)
    (cert := [(2, true, 6), (5, true, 6), (6, true, 6), (9, true, 4), (11, true, 2), (13, true, 6), (16, true, 6), (17, true, 4), (18, true, 2), (21, true, 6), (25, true, 6), (26, true, 1), (27, true, 4), (28, true, 5), (32, true, 5), (34, true, 6), (38, true, 6), (41, true, 6), (46, true, 6), (47, true, 6), (49, true, 6), (50, true, 6), (53, true, 24), (54, true, 56), (57, true, 6), (58, true, 5), (60, true, 1), (61, true, 4), (65, true, 5), (66, true, 18), (69, true, 6), (72, true, 6), (75, true, 6), (78, true, 6), (79, true, 2), (81, true, 3), (82, true, 5), (85, true, 1), (86, true, 1), (87, true, 3), (88, true, 6), (92, true, 6), (95, true, 6), (98, true, 6), (101, true, 6), (102, true, 5), (104, true, 6), (110, true, 1), (112, true, 10), (116, true, 4), (117, true, 6), (119, true, 5), (123, true, 4), (124, true, 6), (128, true, 6), (133, true, 6), (136, true, 6), (140, true, 6), (141, true, 2), (144, true, 1), (148, true, 6), (149, true, 6), (150, true, 2), (151, true, 6), (152, true, 6), (154, true, 6), (156, false, 18), (157, true, 6), (158, true, 24), (159, true, 6), (162, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse8)
    (cert := [(0, true, 180), (1, true, 180), (3, true, 180), (8, true, 180), (13, true, 180), (14, true, 63), (15, true, 117), (16, true, 180), (17, true, 180), (19, true, 45), (22, true, 18), (23, true, 63), (27, true, 180), (28, true, 117), (29, true, 63), (31, true, 20), (32, true, 20), (33, true, 140), (36, true, 63), (37, true, 63), (43, true, 63), (44, true, 54), (46, true, 9), (47, true, 180), (50, true, 180), (51, true, 720), (53, true, 180), (55, true, 117), (57, true, 63), (58, true, 180), (61, true, 180), (63, true, 180), (67, true, 63), (70, true, 63), (73, true, 9), (74, true, 54), (77, true, 63), (79, true, 20), (81, true, 160), (83, true, 180), (85, true, 180), (89, true, 63), (90, true, 18), (91, true, 45), (94, true, 63), (96, true, 54), (97, true, 9), (99, true, 20), (100, true, 200), (101, true, 60), (102, true, 40), (103, true, 40), (107, true, 63), (111, true, 360), (115, true, 180), (119, true, 200), (120, true, 160), (122, true, 20), (123, true, 200), (124, true, 63), (126, true, 63), (130, true, 36), (131, true, 27), (134, true, 63), (139, true, 63), (142, true, 63), (143, true, 27), (147, true, 180), (150, true, 180), (151, true, 180), (152, true, 180), (154, true, 180), (157, true, 180), (158, true, 180), (162, true, 117), (163, false, 720)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse8)
    (cert := [(0, true, 70), (1, true, 70), (3, true, 70), (7, true, 60), (8, true, 70), (13, true, 10), (16, true, 70), (17, true, 70), (20, true, 14), (22, true, 14), (23, true, 14), (24, true, 14), (27, true, 40), (28, true, 40), (31, true, 20), (33, true, 20), (35, true, 28), (37, true, 28), (42, true, 14), (43, true, 14), (44, true, 28), (47, true, 42), (49, true, 70), (50, true, 70), (52, true, 70), (53, true, 70), (55, true, 70), (56, true, 28), (58, true, 40), (60, true, 20), (62, true, 20), (63, true, 40), (67, true, 28), (70, true, 28), (73, true, 14), (74, true, 14), (77, true, 28), (79, true, 30), (81, true, 10), (82, true, 10), (84, true, 30), (85, true, 40), (89, true, 28), (90, true, 14), (91, true, 14), (94, true, 28), (96, true, 28), (99, true, 30), (101, true, 50), (103, true, 30), (107, true, 28), (110, true, 60), (112, true, 50), (114, true, 10), (117, true, 10), (118, true, 30), (119, true, 70), (123, true, 10), (124, true, 28), (126, true, 28), (130, true, 14), (131, true, 14), (134, true, 28), (139, true, 28), (143, true, 5), (145, true, 28), (146, true, 2), (147, true, 70), (150, true, 70), (151, true, 70), (152, true, 70), (154, true, 42), (157, true, 70), (158, true, 70), (159, true, 70), (162, true, 70), (163, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

