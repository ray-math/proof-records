import ProofLab.Erdos1011SparseS9A4L5B1R127J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse1)
    (cert := [(1, true, 4), (3, true, 4), (4, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (17, true, 4), (18, true, 4), (21, true, 2), (24, true, 2), (25, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (36, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (48, true, 4), (49, true, 2), (50, true, 4), (52, true, 2), (53, true, 2), (54, true, 2), (62, true, 2), (64, true, 2), (65, true, 2), (69, true, 2), (71, true, 2), (72, true, 1), (74, true, 1), (77, true, 2), (78, true, 4), (79, true, 4), (80, true, 4), (82, false, 4), (83, true, 8)])
    (bcert := [(236, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse1)
    (cert := [(31, true, 1), (55, true, 1), (56, true, 1), (58, true, 1), (81, false, 1), (82, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse1)
    (cert := [(0, true, 40), (2, true, 40), (3, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (11, true, 35), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 5), (16, true, 30), (19, true, 170), (22, true, 35), (24, true, 35), (27, true, 35), (28, true, 8), (29, true, 8), (30, true, 8), (32, true, 32), (33, true, 32), (34, true, 32), (35, true, 25), (36, true, 10), (38, true, 35), (39, true, 35), (41, true, 30), (42, true, 5), (43, true, 32), (45, true, 16), (46, true, 20), (47, true, 15), (48, true, 32), (49, true, 16), (51, true, 16), (52, true, 24), (54, true, 24), (55, true, 8), (57, true, 8), (59, true, 20), (60, true, 5), (61, true, 10), (63, true, 35), (65, true, 35), (68, true, 35), (70, true, 35), (72, true, 8), (75, true, 7), (76, true, 5), (78, true, 40), (79, true, 40), (80, true, 5), (81, true, 96), (84, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse1)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (11, true, 5), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 5), (20, true, 10), (21, true, 5), (23, true, 5), (26, true, 5), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 8), (33, true, 8), (34, true, 8), (36, true, 5), (37, true, 5), (39, true, 5), (41, true, 5), (43, true, 8), (45, true, 4), (47, true, 5), (48, true, 8), (49, true, 4), (51, true, 4), (52, true, 6), (54, true, 6), (55, true, 2), (57, true, 2), (59, true, 5), (63, true, 5), (66, true, 5), (67, true, 5), (71, true, 5), (73, true, 2), (76, true, 3), (78, true, 10), (79, true, 10), (80, true, 5), (81, true, 24), (84, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

