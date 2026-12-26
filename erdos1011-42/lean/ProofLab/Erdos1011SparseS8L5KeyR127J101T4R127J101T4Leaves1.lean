import ProofLab.Erdos1011SparseS8L5KeyR127J101T4R127J101T4Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse1)
    (cert := [(2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 2), (12, true, 2), (15, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 38), (26, true, 6), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 6), (35, true, 6), (39, true, 12), (41, true, 2), (42, true, 4), (44, true, 6), (46, true, 3), (49, true, 2), (51, true, 2), (53, false, 38)])
    (bcert := [(230, false, 4), (236, false, 4), (238, false, 4), (244, false, 4), (246, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (12, true, 2), (13, true, 8), (15, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (28, true, 2), (31, true, 2), (36, true, 2), (37, true, 4), (41, true, 2), (43, true, 2), (46, true, 1), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse1)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (14, true, 2), (15, true, 2), (16, true, 10), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (29, true, 2), (33, true, 2), (34, true, 2), (38, true, 4), (41, true, 2), (43, true, 2), (46, true, 1), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (55, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 4 ++ [⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t4_sparse1)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (26, true, 2), (27, true, 10), (30, true, 2), (33, true, 2), (36, true, 2), (40, true, 4), (41, true, 2), (45, true, 2), (46, true, 1), (47, true, 2), (50, true, 2), (51, true, 2), (54, true, 2), (55, true, 2), (56, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

