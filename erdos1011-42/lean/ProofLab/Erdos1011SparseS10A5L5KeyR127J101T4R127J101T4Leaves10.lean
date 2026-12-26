import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T4R127J101T4Sparse10

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse10)
    (cert := [(0, true, 154), (3, true, 154), (4, true, 132), (5, true, 154), (6, true, 154), (8, true, 154), (12, true, 22), (15, true, 154), (16, true, 154), (18, true, 140), (19, true, 140), (22, true, 88), (23, true, 88), (27, true, 88), (29, true, 112), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 42), (35, true, 14), (36, true, 70), (37, true, 140), (41, true, 140), (44, true, 1400), (46, true, 154), (47, true, 154), (48, true, 154), (51, true, 140), (60, true, 66), (62, true, 22), (64, true, 88), (65, true, 44), (66, true, 44), (68, true, 140), (72, true, 140), (74, true, 98), (76, true, 28), (77, true, 14), (78, true, 140), (83, true, 66), (85, true, 22), (86, true, 88), (89, true, 88), (90, true, 140), (94, true, 140), (97, true, 126), (98, true, 14), (99, true, 140), (102, true, 88), (105, true, 22), (107, true, 132), (112, true, 140), (113, true, 66), (114, true, 44), (115, true, 132), (117, true, 22), (118, true, 154), (119, true, 66), (120, true, 22), (122, true, 22), (125, true, 140), (128, true, 140), (132, true, 56), (135, true, 84), (137, true, 140), (144, true, 140), (145, true, 11), (146, true, 63), (147, true, 3), (149, true, 154), (150, true, 154), (153, true, 154), (154, true, 154), (157, true, 462), (158, false, 1400)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse10)
    (cert := [(0, true, 154), (3, true, 22), (6, true, 154), (9, true, 132), (11, true, 154), (12, true, 154), (15, true, 154), (16, true, 154), (17, true, 28), (18, true, 98), (19, true, 42), (20, true, 84), (21, true, 88), (25, true, 88), (26, true, 88), (30, true, 14), (32, true, 112), (34, true, 126), (38, true, 70), (39, true, 56), (41, true, 84), (42, true, 42), (45, true, 154), (46, true, 154), (47, true, 154), (48, true, 154), (49, true, 1260), (52, true, 126), (62, true, 88), (63, true, 22), (64, true, 66), (65, true, 88), (70, true, 126), (71, true, 126), (76, true, 126), (80, true, 126), (83, true, 88), (86, true, 88), (88, true, 88), (92, true, 126), (93, true, 126), (97, true, 126), (100, true, 126), (102, true, 66), (103, true, 66), (105, true, 66), (107, true, 44), (108, true, 28), (111, true, 98), (113, true, 132), (114, true, 44), (116, true, 66), (117, true, 22), (118, true, 66), (119, true, 66), (120, true, 66), (121, true, 44), (122, true, 22), (126, true, 126), (131, true, 126), (133, true, 28), (135, true, 70), (136, true, 28), (140, true, 126), (142, true, 126), (145, true, 11), (146, true, 49), (147, true, 17), (149, true, 154), (150, true, 154), (151, true, 154), (153, true, 154), (154, true, 154), (157, true, 462), (158, true, 154), (160, false, 1260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse10)
    (cert := [(0, true, 14), (3, true, 4), (5, true, 14), (6, true, 14), (9, true, 10), (12, true, 14), (15, true, 14), (16, true, 14), (17, true, 2), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 9), (25, true, 9), (26, true, 4), (28, true, 5), (30, true, 6), (34, true, 6), (38, true, 2), (39, true, 4), (41, true, 6), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 14), (50, true, 14), (53, true, 6), (60, true, 1), (62, true, 8), (63, true, 3), (64, true, 6), (65, true, 9), (67, true, 6), (71, true, 6), (75, true, 6), (82, true, 6), (83, true, 9), (86, true, 9), (88, true, 9), (91, true, 6), (93, true, 6), (96, true, 6), (101, true, 6), (102, true, 4), (103, true, 5), (104, true, 14), (110, true, 6), (113, true, 11), (114, true, 1), (116, true, 11), (117, true, 4), (118, true, 10), (119, true, 5), (120, true, 5), (121, true, 3), (122, true, 4), (123, true, 2), (124, true, 4), (127, true, 4), (130, true, 2), (133, true, 4), (135, true, 2), (139, true, 4), (140, true, 2), (143, true, 6), (145, true, 2), (147, true, 4), (148, true, 1), (149, true, 14), (150, true, 14), (153, true, 14), (154, true, 14), (157, true, 42), (158, true, 14), (160, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t4_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t4_sparse10)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 5), (3, true, 10), (7, true, 5), (10, true, 10), (12, true, 10), (13, true, 7), (14, true, 3), (16, true, 10), (17, true, 3), (20, true, 3), (22, true, 5), (23, true, 3), (24, true, 2), (27, true, 5), (32, true, 3), (33, true, 3), (37, true, 3), (40, true, 2), (43, true, 1), (45, true, 7), (51, true, 3), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (61, true, 5), (64, true, 5), (65, true, 5), (69, true, 3), (73, true, 3), (74, true, 3), (79, true, 2), (81, true, 1), (84, true, 5), (87, true, 5), (88, true, 5), (91, true, 3), (95, true, 3), (96, true, 3), (101, true, 3), (102, true, 5), (106, true, 5), (107, true, 5), (109, true, 3), (114, true, 5), (115, true, 10), (118, true, 10), (120, true, 5), (123, true, 2), (124, true, 1), (129, true, 2), (130, true, 1), (134, true, 3), (138, true, 3), (141, true, 3), (147, true, 3), (148, true, 2), (149, true, 10), (151, true, 10), (152, true, 10), (153, true, 10), (154, true, 10), (158, true, 7), (159, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t4_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

