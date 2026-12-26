import ProofLab.Erdos1011SparseS9A5L5B3R127J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse1)
    (cert := [(30, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (116, true, 1), (117, true, 1), (118, true, 1), (122, false, 1), (125, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse1)
    (cert := [(0, true, 55), (3, true, 5), (5, true, 50), (7, true, 10), (8, true, 5), (9, true, 5), (10, true, 25), (11, true, 5), (12, true, 25), (13, true, 25), (14, true, 5), (15, true, 25), (16, true, 5), (17, true, 25), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 25), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 300), (29, true, 5), (30, true, 75), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 50), (41, true, 40), (42, true, 425), (43, true, 425), (44, true, 5), (48, true, 25), (49, true, 25), (50, true, 5), (51, true, 25), (52, true, 5), (53, true, 25), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 25), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 25), (65, true, 5), (66, true, 25), (67, true, 50), (69, true, 25), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 5), (74, true, 27), (75, true, 27), (76, true, 21), (77, true, 25), (78, true, 25), (79, true, 25), (80, true, 25), (81, true, 5), (82, true, 50), (83, true, 32), (84, true, 32), (85, true, 11), (86, true, 2), (87, true, 52), (88, true, 25), (89, true, 5), (90, true, 25), (91, true, 75), (93, true, 5), (94, true, 5), (95, true, 5), (96, true, 5), (97, true, 25), (98, true, 5), (99, true, 25), (100, true, 75), (102, true, 5), (103, true, 5), (104, true, 5), (105, true, 5), (106, true, 25), (107, true, 75), (108, true, 5), (109, true, 75), (111, true, 5), (112, true, 25), (114, true, 355), (115, true, 330), (116, true, 130), (117, true, 130), (118, true, 430), (119, true, 50), (120, true, 5), (121, false, 325), (122, false, 100), (123, false, 75), (124, true, 940)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse1)
    (cert := [(28, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (114, true, 1), (115, true, 1), (118, true, 1), (121, false, 1), (123, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse1)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (12, true, 5), (13, true, 5), (15, true, 5), (28, true, 10), (31, true, 10), (32, true, 20), (33, true, 20), (34, true, 10), (48, true, 5), (49, true, 5), (51, true, 5), (68, true, 10), (74, true, 6), (75, true, 6), (76, true, 3), (78, true, 5), (79, true, 5), (80, true, 5), (82, true, 10), (83, true, 6), (84, true, 6), (85, true, 3), (86, true, 1), (87, true, 11), (92, true, 10), (101, true, 10), (107, true, 10), (110, true, 10), (113, true, 5), (114, true, 20), (115, true, 10), (117, true, 10), (118, true, 20), (119, true, 10), (121, false, 10), (122, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

