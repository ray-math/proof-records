import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse0)
    (cert := [(2, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (9, true, 3), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (28, true, 11), (50, true, 4), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (59, true, 4), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (69, true, 1), (72, true, 4), (75, true, 1), (76, true, 1), (77, true, 1), (79, true, 1), (82, true, 2), (83, true, 1), (85, true, 1), (94, false, 4), (96, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse0)
    (cert := [(2, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (8, true, 3), (9, true, 15), (10, true, 3), (11, true, 1), (12, true, 3), (14, true, 1), (15, true, 3), (16, true, 1), (17, true, 18), (29, true, 69), (30, true, 33), (33, true, 4), (35, true, 3), (36, true, 1), (38, true, 4), (42, true, 33), (43, true, 1), (44, true, 3), (46, true, 4), (47, true, 3), (48, true, 1), (49, true, 18), (52, true, 1), (54, true, 2), (55, true, 8), (56, true, 11), (58, true, 18), (61, true, 3), (63, true, 19), (66, true, 2), (69, true, 20), (71, true, 18), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 3), (79, true, 3), (81, true, 4), (82, true, 5), (83, true, 3), (85, true, 3), (86, false, 33), (87, false, 33), (94, false, 18), (96, true, 69)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse0)
    (cert := [(0, true, 26), (1, true, 26), (3, true, 26), (4, true, 26), (5, true, 24), (7, true, 2), (8, true, 26), (10, true, 14), (13, true, 14), (16, true, 14), (18, true, 26), (21, true, 26), (22, true, 26), (23, true, 26), (24, true, 12), (25, true, 26), (26, true, 26), (27, true, 26), (31, true, 12), (32, true, 2), (34, true, 10), (36, true, 4), (37, true, 14), (43, true, 14), (45, true, 14), (48, true, 14), (50, true, 26), (52, true, 10), (53, true, 24), (55, true, 6), (57, true, 26), (60, true, 16), (61, true, 12), (62, true, 12), (64, true, 2), (67, true, 12), (68, true, 16), (69, true, 12), (70, true, 2), (73, true, 26), (76, true, 26), (80, true, 1), (81, true, 12), (84, true, 26), (94, false, 26), (95, true, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(425, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩, ⟨[(452, (1 : Int))], some (1 : Int), none⟩, ⟨[(453, (1 : Int))], some (1 : Int), none⟩, ⟨[(456, (1 : Int))], some (1 : Int), none⟩, ⟨[(457, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse0)
    (cert := [(30, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (86, false, 1), (94, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

