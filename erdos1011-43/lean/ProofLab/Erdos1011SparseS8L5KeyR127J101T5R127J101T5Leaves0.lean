import ProofLab.Erdos1011SparseS8L5KeyR127J101T5R127J101T5Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t5_sparse0)
    (cert := [(0, true, 2), (1, true, 4), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 2), (14, true, 2), (15, true, 4), (21, true, 28), (23, true, 4), (24, true, 4), (26, true, 4), (28, true, 4), (29, true, 4), (31, true, 6), (36, true, 6), (41, true, 6), (43, true, 2), (44, true, 4), (45, true, 12), (50, true, 4), (51, true, 2), (54, true, 4), (57, true, 2), (58, true, 3), (63, true, 4), (64, true, 4), (65, true, 4), (68, false, 28)])
    (bcert := [(230, false, 2), (236, false, 2), (238, false, 2), (244, false, 2), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t5_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (12, true, 4), (17, true, 4), (22, true, 10), (23, true, 10), (24, true, 10), (26, true, 10), (28, true, 10), (29, true, 10), (32, true, 4), (37, true, 4), (42, true, 4), (44, true, 4), (46, true, 6), (47, true, 6), (48, true, 2), (50, true, 4), (56, true, 4), (58, true, 2), (59, true, 3), (60, true, 10), (63, true, 10), (64, true, 6), (65, true, 4), (68, true, 10), (69, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t5_sparse0)
    (cert := [(0, true, 50), (3, true, 10), (5, true, 20), (6, true, 40), (7, true, 40), (8, true, 6), (10, true, 10), (11, true, 10), (13, true, 68), (16, true, 14), (18, true, 10), (19, true, 34), (22, true, 40), (23, true, 40), (24, true, 40), (25, true, 10), (26, true, 30), (27, true, 10), (28, true, 40), (29, true, 30), (30, true, 10), (32, true, 14), (33, true, 10), (34, true, 10), (35, true, 10), (37, true, 14), (38, true, 10), (39, true, 10), (40, true, 10), (42, true, 14), (44, true, 14), (46, true, 26), (47, true, 16), (48, true, 12), (49, true, 10), (50, true, 20), (52, true, 4), (53, true, 10), (55, true, 14), (58, true, 7), (59, true, 13), (60, true, 50), (61, true, 50), (62, true, 36), (63, true, 50), (64, true, 84), (65, true, 40), (66, true, 10), (67, false, 34), (68, true, 40), (69, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 5 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t5_sparse0)
    (cert := [(0, true, 2), (1, true, 4), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 2), (9, true, 2), (14, true, 2), (15, true, 4), (20, true, 2), (21, true, 26), (23, true, 4), (24, true, 4), (26, true, 4), (28, true, 4), (29, true, 4), (31, true, 6), (36, true, 6), (41, true, 6), (43, true, 2), (44, true, 4), (45, true, 12), (50, true, 4), (52, true, 2), (54, true, 4), (57, true, 2), (58, true, 3), (63, true, 4), (64, true, 4), (65, true, 4), (67, true, 2), (68, false, 26)])
    (bcert := [(230, false, 2), (236, false, 2), (238, false, 2), (244, false, 2), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

