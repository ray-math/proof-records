import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (29, true, 1), (34, true, 18), (37, true, 2), (40, true, 6), (42, true, 2), (44, true, 6), (70, true, 2), (72, true, 2), (74, true, 2), (78, true, 2), (82, true, 1), (83, true, 1), (85, true, 1), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 3), (92, true, 2), (95, false, 1), (96, false, 22)])
    (bcert := [(102, false, 2), (108, false, 2), (110, false, 2), (116, false, 2), (118, false, 2), (236, false, 2), (244, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse0)
    (cert := [(0, true, 6), (2, true, 8), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 4), (10, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (21, true, 14), (24, true, 4), (25, true, 2), (27, true, 2), (32, true, 4), (33, true, 6), (35, true, 8), (36, true, 8), (37, true, 2), (38, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 4), (46, true, 36), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (53, true, 4), (55, true, 4), (56, true, 20), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 2), (67, true, 2), (69, true, 4), (71, true, 2), (73, true, 4), (75, true, 2), (77, true, 4), (79, true, 4), (84, true, 6), (86, true, 1), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 2), (93, true, 4), (94, true, 2), (96, true, 6), (97, false, 6), (98, false, 8), (99, false, 20), (100, false, 36), (101, false, 4), (102, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse0)
    (cert := [(0, true, 1), (2, true, 1), (6, true, 1), (8, true, 1), (11, true, 1), (14, true, 1), (17, true, 1), (22, true, 3), (23, true, 1), (25, true, 2), (28, true, 1), (29, true, 2), (31, true, 1), (33, true, 5), (35, true, 2), (36, true, 4), (37, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (42, true, 2), (43, true, 2), (45, true, 1), (46, true, 17), (48, true, 2), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (55, true, 1), (56, true, 5), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 2), (67, true, 2), (69, true, 4), (71, true, 1), (73, true, 3), (75, true, 1), (77, true, 1), (79, true, 1), (84, true, 3), (86, true, 1), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 5), (92, true, 1), (93, true, 1), (94, true, 1), (95, false, 2), (97, false, 5), (98, false, 4), (99, false, 5), (100, false, 17), (101, false, 1), (102, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse0)
    (cert := [(0, true, 10), (2, true, 10), (6, true, 6), (8, true, 6), (16, true, 4), (19, true, 6), (20, true, 6), (24, true, 4), (26, true, 6), (30, true, 2), (32, true, 2), (35, true, 8), (36, true, 18), (37, true, 6), (40, true, 2), (41, true, 4), (42, true, 6), (43, true, 6), (45, true, 4), (46, true, 6), (47, true, 6), (52, true, 4), (53, true, 4), (54, true, 4), (56, true, 34), (57, true, 6), (62, true, 4), (63, true, 4), (64, true, 4), (66, true, 6), (68, true, 6), (70, true, 12), (72, true, 6), (76, true, 4), (80, true, 4), (81, true, 10), (86, true, 3), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 4), (91, true, 10), (92, true, 6), (93, true, 4), (96, true, 2), (98, false, 18), (99, false, 34), (100, false, 6), (101, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

