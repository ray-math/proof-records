import ProofLab.Erdos1011SparseS9A5L5B3R127J101T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse1)
    (cert := [(0, true, 170), (1, true, 170), (2, true, 170), (4, true, 170), (8, true, 170), (9, true, 170), (10, true, 170), (12, true, 10), (13, true, 85), (14, true, 85), (15, true, 85), (16, true, 10), (17, true, 10), (29, true, 170), (30, true, 170), (31, true, 85), (32, true, 85), (33, true, 85), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 170), (41, true, 102), (42, true, 102), (43, true, 51), (44, true, 10), (45, true, 85), (46, true, 85), (47, true, 85), (48, true, 170), (51, true, 102), (52, true, 102), (53, true, 51), (54, true, 17), (55, true, 187), (57, true, 10), (58, true, 10), (59, true, 140), (60, true, 40), (62, true, 10), (63, true, 10), (64, true, 130), (66, true, 50), (67, true, 10), (69, true, 150), (70, true, 30), (71, true, 50), (72, true, 130), (73, true, 10), (74, true, 75), (78, true, 170), (79, true, 160), (80, true, 170), (82, false, 10), (83, false, 10), (84, false, 180), (86, true, 340)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse1)
    (cert := [(2, true, 5), (3, true, 5), (5, true, 5), (7, true, 5), (8, true, 5), (10, true, 5), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (25, true, 5), (26, true, 4), (27, true, 5), (28, true, 5), (31, true, 1), (32, true, 1), (33, true, 1), (39, true, 5), (40, true, 1), (41, true, 3), (42, true, 4), (46, true, 3), (47, true, 4), (49, true, 1), (50, true, 1), (51, true, 4), (52, true, 2), (53, true, 1), (56, true, 2), (59, true, 1), (61, true, 5), (65, true, 4), (66, true, 2), (68, true, 5), (70, true, 1), (71, true, 3), (72, true, 3), (74, true, 1), (75, true, 2), (76, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (84, false, 6), (85, true, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse1)
    (cert := [(18, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (76, true, 1), (77, true, 1), (80, true, 1), (82, false, 1), (84, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse1)
    (cert := [(2, true, 10), (3, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (13, true, 5), (14, true, 5), (15, true, 5), (18, true, 10), (19, true, 10), (20, true, 20), (21, true, 20), (22, true, 10), (31, true, 5), (32, true, 5), (33, true, 5), (39, true, 10), (41, true, 6), (42, true, 6), (43, true, 3), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 10), (51, true, 6), (52, true, 6), (53, true, 3), (54, true, 1), (55, true, 11), (61, true, 10), (65, true, 10), (68, true, 10), (72, true, 10), (74, true, 5), (76, true, 20), (77, true, 10), (79, true, 10), (80, true, 20), (81, true, 10), (82, false, 10), (83, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

