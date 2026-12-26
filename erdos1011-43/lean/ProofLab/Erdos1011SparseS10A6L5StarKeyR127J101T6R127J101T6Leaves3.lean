import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t6_sparse3)
    (cert := [(27, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (85, false, 1), (88, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t6_sparse3)
    (cert := [(26, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (84, false, 1), (87, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t6_sparse3)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (23, true, 1), (24, true, 1), (30, true, 1), (31, true, 1), (33, true, 1), (35, true, 2), (36, true, 2), (37, true, 1), (38, true, 1), (39, true, 2), (47, true, 1), (48, true, 1), (51, true, 1), (52, true, 1), (54, true, 1), (58, true, 2), (59, true, 1), (60, true, 1), (62, true, 1), (63, true, 1), (64, true, 2), (66, true, 2), (67, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (74, true, 1), (75, true, 1), (77, true, 1), (78, true, 1), (80, true, 1), (81, true, 2), (82, true, 2), (83, true, 2), (86, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t6_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 6 ++ [⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t6_sparse3)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (11, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 1), (22, true, 2), (25, true, 6), (28, true, 2), (29, true, 34), (30, true, 3), (32, true, 3), (33, true, 2), (34, true, 1), (40, true, 32), (48, true, 6), (49, true, 1), (50, true, 2), (52, true, 1), (53, true, 2), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (61, true, 9), (65, true, 9), (67, true, 9), (68, true, 2), (69, true, 2), (70, true, 2), (73, true, 6), (76, true, 6), (79, true, 6), (80, true, 3), (81, true, 2), (82, true, 2), (83, true, 2), (85, true, 36), (86, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

