import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse3)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (7, true, 6), (8, true, 6), (11, true, 3), (13, true, 3), (16, true, 3), (17, true, 4), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 3), (30, true, 3), (32, true, 6), (33, true, 3), (35, true, 3), (37, true, 3), (38, true, 2), (39, true, 2), (44, true, 3), (47, true, 3), (50, true, 3), (51, true, 4), (56, true, 3), (58, true, 6), (61, true, 4), (63, true, 6), (64, true, 3), (69, true, 6), (72, true, 3), (74, true, 2), (77, true, 2), (82, true, 4), (83, true, 2), (84, true, 1), (87, true, 6), (90, true, 9), (91, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (9, true, 8), (17, true, 6), (18, true, 2), (19, true, 2), (27, true, 38), (29, true, 8), (40, true, 10), (41, true, 2), (42, true, 10), (43, true, 2), (53, true, 10), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (62, true, 10), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 4), (75, true, 2), (76, true, 2), (77, true, 2), (79, true, 10), (85, true, 5), (87, true, 2), (88, false, 8), (89, true, 14), (91, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse3)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (7, true, 24), (8, true, 24), (9, true, 36), (10, true, 2), (11, true, 23), (13, true, 23), (14, true, 2), (15, true, 3), (16, true, 22), (17, true, 60), (28, true, 24), (29, true, 216), (30, true, 22), (31, true, 3), (36, true, 25), (37, true, 25), (38, true, 60), (41, true, 24), (42, true, 240), (43, true, 24), (44, true, 1), (45, true, 24), (46, true, 1), (47, true, 24), (48, true, 24), (49, true, 1), (52, true, 24), (54, true, 12), (55, true, 24), (59, true, 85), (60, true, 60), (63, true, 24), (66, true, 61), (67, true, 21), (69, true, 23), (71, true, 41), (73, true, 60), (78, true, 24), (80, true, 24), (81, true, 12), (83, true, 25), (85, true, 5), (87, true, 24), (88, false, 216), (89, true, 288), (91, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse3)
    (cert := [(2, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (10, true, 12), (12, true, 12), (16, true, 12), (17, true, 14), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 24), (24, true, 24), (25, true, 24), (26, true, 12), (29, true, 12), (30, true, 12), (34, true, 12), (37, true, 12), (38, true, 8), (40, true, 6), (41, true, 24), (42, true, 36), (43, true, 24), (45, true, 12), (46, true, 12), (49, true, 12), (53, true, 14), (57, true, 24), (58, true, 12), (60, true, 14), (64, true, 12), (65, true, 24), (69, true, 12), (71, true, 24), (77, true, 14), (79, true, 4), (82, true, 10), (83, true, 7), (84, true, 5), (86, true, 24), (88, false, 12), (89, true, 84), (90, true, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

