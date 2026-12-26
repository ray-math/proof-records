import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Sparse8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse8)
    (cert := [(0, true, 20), (1, true, 14), (2, true, 6), (4, true, 14), (8, true, 6), (9, true, 6), (14, true, 6), (15, true, 20), (16, true, 20), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 6), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 6), (27, true, 14), (28, true, 20), (30, true, 6), (31, true, 6), (33, true, 6), (35, true, 14), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 7), (40, true, 14), (42, true, 14), (43, true, 14), (44, true, 20), (45, true, 14), (46, true, 6), (47, true, 40), (48, true, 14), (49, true, 14), (52, true, 6), (54, true, 6), (57, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse8)
    (cert := [(0, true, 20), (2, true, 6), (3, true, 14), (4, true, 14), (8, true, 6), (9, true, 6), (10, true, 14), (13, true, 2), (14, true, 4), (15, true, 20), (16, true, 20), (17, true, 14), (18, true, 14), (20, true, 14), (21, true, 6), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 6), (26, true, 20), (30, true, 6), (31, true, 20), (33, true, 6), (34, true, 14), (37, true, 2), (38, true, 4), (39, true, 7), (40, true, 14), (41, true, 14), (43, true, 14), (44, true, 20), (45, true, 14), (46, true, 6), (47, true, 40), (48, true, 14), (51, true, 20), (52, true, 6), (54, true, 20), (56, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse8)
    (cert := [(0, true, 16), (2, true, 2), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 2), (9, true, 2), (11, true, 14), (12, true, 14), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 14), (18, true, 14), (20, true, 14), (21, true, 2), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 2), (26, true, 16), (29, true, 2), (31, true, 16), (32, true, 2), (34, true, 14), (36, true, 2), (39, true, 7), (40, true, 14), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 16), (45, true, 14), (46, true, 2), (47, true, 4), (48, true, 14), (51, true, 16), (52, true, 2), (54, true, 16), (55, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

