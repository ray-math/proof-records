import ProofLab.Erdos1011SparseS8L5KeyR127J101T4R127J101T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse0)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (15, true, 2), (16, true, 2), (18, true, 3), (22, true, 20), (24, true, 4), (25, true, 2), (27, true, 2), (28, true, 4), (29, true, 2), (31, true, 4), (39, true, 4), (47, true, 4), (51, true, 2), (52, true, 2), (53, true, 8), (58, true, 2), (59, true, 2), (68, true, 2), (69, true, 1), (70, true, 1), (73, true, 2), (74, true, 2), (75, true, 2), (77, true, 2), (78, true, 3), (79, true, 2), (82, false, 6), (83, false, 3), (84, false, 20)])
    (bcert := [(236, false, 2), (238, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse0)
    (cert := [(0, true, 10), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 16), (15, true, 2), (18, true, 1), (23, true, 10), (24, true, 18), (25, true, 10), (28, true, 18), (29, true, 8), (32, true, 2), (40, true, 2), (48, true, 2), (51, true, 2), (54, true, 6), (55, true, 6), (58, true, 10), (63, true, 8), (66, true, 8), (68, true, 2), (71, true, 8), (72, true, 4), (73, true, 1), (74, true, 10), (75, true, 9), (76, true, 7), (77, true, 10), (78, true, 11), (79, true, 10), (82, false, 34), (83, false, 1), (84, true, 10)])
    (bcert := [(102, false, 8), (108, false, 8), (110, false, 6), (116, false, 8), (236, false, 8), (238, false, 26)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse0)
    (cert := [(0, true, 34), (4, true, 6), (5, true, 28), (8, true, 14), (12, true, 6), (14, true, 6), (15, true, 34), (16, true, 8), (19, true, 28), (20, true, 22), (21, true, 6), (22, true, 182), (24, true, 28), (25, true, 28), (26, true, 6), (27, true, 34), (28, true, 34), (30, true, 6), (31, true, 42), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 4), (37, true, 2), (38, true, 6), (39, true, 42), (41, true, 6), (42, true, 6), (43, true, 6), (45, true, 6), (47, true, 42), (49, true, 6), (51, true, 28), (52, true, 14), (53, true, 84), (56, true, 6), (58, true, 22), (60, true, 10), (61, true, 16), (62, true, 2), (63, true, 4), (66, true, 6), (68, true, 28), (71, true, 14), (73, true, 21), (74, true, 34), (75, true, 34), (77, true, 34), (78, true, 26), (79, true, 28), (80, true, 6), (82, false, 42), (83, true, 50), (84, false, 182)])
    (bcert := [(230, false, 14), (236, false, 14), (238, false, 8), (244, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse0)
    (cert := [(0, true, 36), (5, true, 37), (8, true, 18), (9, true, 37), (10, true, 108), (11, true, 1), (13, true, 1), (17, true, 1), (19, true, 37), (20, true, 37), (23, true, 37), (24, true, 108), (25, true, 36), (28, true, 108), (29, true, 72), (30, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (37, true, 1), (38, true, 1), (41, true, 1), (42, true, 1), (44, true, 1), (46, true, 1), (50, true, 1), (54, true, 18), (55, true, 36), (57, true, 1), (58, true, 34), (61, true, 21), (63, true, 11), (64, true, 33), (65, true, 11), (66, true, 33), (67, true, 22), (68, true, 18), (71, true, 36), (72, true, 27), (74, true, 36), (75, true, 36), (76, true, 37), (77, true, 37), (78, true, 37), (79, true, 36), (81, true, 1), (82, false, 235), (83, true, 74), (84, true, 37)])
    (bcert := [(102, false, 54), (108, false, 54), (110, false, 71), (116, false, 54), (236, false, 72), (238, false, 162)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

