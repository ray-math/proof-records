import ProofLab.Erdos1011SparseS8L5KeyR239J101T2R239J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R239J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R239J101t2_sparse0)
    (cert := [(0, true, 20), (1, true, 5), (2, true, 18), (5, true, 2), (7, true, 18), (8, true, 18), (9, true, 4), (10, true, 18), (12, true, 18), (13, true, 13), (16, true, 18), (17, true, 18), (18, true, 2), (23, true, 2), (28, true, 9), (29, true, 2), (35, true, 2), (36, true, 7), (39, true, 85), (42, true, 18), (43, true, 2), (45, true, 27), (46, true, 20), (48, true, 36), (54, true, 2), (60, true, 1), (62, true, 1), (67, true, 18), (69, true, 11), (73, true, 9), (75, true, 16), (76, true, 2), (77, true, 9), (79, true, 13), (80, true, 18), (81, true, 18), (83, true, 11), (84, true, 18), (85, true, 2), (88, false, 103)])
    (bcert := [(102, false, 9), (108, false, 9), (118, false, 9), (228, false, 9), (244, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R239J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R239J101t2_sparse0)
    (cert := [(3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 14), (15, true, 4), (22, true, 12), (25, true, 2), (26, true, 2), (27, true, 2), (32, true, 12), (35, true, 6), (47, true, 2), (48, true, 2), (49, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (74, true, 6), (78, true, 3), (83, true, 14), (89, false, 12), (90, false, 12)])
    (bcert := [(118, false, 6), (244, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R239J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R239J101t2_sparse0)
    (cert := [(0, true, 6), (4, true, 3), (5, true, 9), (10, true, 9), (11, true, 4), (14, true, 2), (17, true, 4), (18, true, 1), (19, true, 4), (20, true, 2), (22, true, 16), (23, true, 5), (24, true, 2), (28, true, 4), (29, true, 5), (31, true, 2), (33, true, 9), (34, true, 5), (36, true, 4), (37, true, 61), (40, true, 11), (41, true, 5), (44, true, 2), (46, true, 4), (47, true, 2), (49, true, 2), (50, true, 5), (51, true, 5), (53, true, 2), (55, true, 7), (56, true, 2), (57, true, 5), (58, true, 5), (59, true, 2), (61, true, 7), (63, true, 2), (64, true, 5), (65, true, 9), (68, true, 2), (70, true, 7), (72, true, 2), (75, true, 2), (76, true, 2), (78, true, 2), (79, true, 6), (80, true, 6), (81, true, 11), (82, true, 11), (83, true, 7), (84, true, 4), (86, true, 2), (87, true, 5), (88, true, 11), (89, false, 16), (90, true, 14), (91, false, 61)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R239J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R239J101t2_sparse0)
    (cert := [(0, true, 3), (5, true, 2), (10, true, 2), (11, true, 2), (17, true, 2), (21, true, 1), (22, true, 3), (24, true, 1), (28, true, 2), (30, true, 1), (33, true, 2), (36, true, 2), (38, true, 2), (40, true, 3), (43, true, 1), (46, true, 2), (47, true, 1), (49, true, 1), (52, true, 1), (54, true, 1), (56, true, 1), (59, true, 1), (62, true, 1), (63, true, 1), (66, true, 2), (68, true, 1), (71, true, 1), (72, true, 1), (76, true, 2), (78, true, 1), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 1), (84, true, 2), (86, true, 1), (88, true, 3), (89, false, 3), (90, true, 2), (91, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

