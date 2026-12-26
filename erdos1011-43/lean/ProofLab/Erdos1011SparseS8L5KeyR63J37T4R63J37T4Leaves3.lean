import ProofLab.Erdos1011SparseS8L5KeyR63J37T4R63J37T4Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse3)
    (cert := [(0, true, 249), (3, true, 32), (5, true, 22), (6, true, 29), (8, true, 6), (9, true, 14), (10, true, 32), (11, true, 18), (12, true, 16), (13, true, 3), (16, true, 3), (18, true, 3), (22, true, 214), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 246), (33, true, 35), (34, true, 246), (38, true, 3), (40, true, 3), (41, true, 32), (43, true, 16), (44, true, 3), (45, true, 1), (46, true, 2), (47, true, 3), (48, true, 3), (50, true, 32), (51, true, 16), (52, true, 48), (55, true, 10), (56, true, 32), (57, true, 6), (58, true, 3), (61, true, 35), (62, true, 13), (64, true, 48), (66, true, 3), (68, true, 32), (69, true, 16), (70, true, 96), (73, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (80, true, 24), (81, true, 249), (82, true, 249), (83, true, 32), (84, true, 3), (85, false, 262), (86, false, 3), (87, true, 527)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse3)
    (cert := [(0, true, 1), (1, true, 1), (9, true, 1), (10, true, 1), (12, true, 1), (19, true, 7), (26, true, 1), (27, true, 1), (28, true, 8), (42, true, 1), (43, true, 1), (49, true, 1), (50, true, 1), (54, true, 2), (56, true, 1), (57, true, 1), (60, true, 1), (61, true, 1), (64, true, 1), (65, true, 1), (67, true, 2), (72, true, 4), (80, true, 1), (81, true, 1), (82, true, 8), (83, true, 1), (85, false, 2), (86, true, 10), (87, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse3)
    (cert := [(0, true, 77), (1, true, 11), (3, true, 5), (6, true, 1), (9, true, 12), (10, true, 12), (12, true, 6), (14, true, 1), (15, true, 1), (17, true, 1), (20, true, 77), (21, true, 77), (22, true, 65), (26, true, 12), (27, true, 11), (36, true, 1), (37, true, 1), (39, true, 1), (41, true, 12), (43, true, 6), (49, true, 6), (50, true, 9), (51, true, 4), (52, true, 18), (56, true, 11), (57, true, 8), (59, true, 2), (60, true, 9), (61, true, 10), (63, true, 2), (64, true, 18), (68, true, 12), (69, true, 6), (70, true, 36), (74, true, 1), (78, true, 1), (79, true, 1), (80, true, 8), (81, true, 77), (82, true, 77), (83, true, 12), (85, false, 83), (86, true, 23), (87, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse3)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (4, true, 1), (7, true, 1), (11, true, 1), (12, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (35, true, 10), (41, true, 2), (49, true, 1), (51, true, 1), (53, true, 2), (55, true, 1), (56, true, 1), (60, true, 1), (61, true, 1), (65, true, 2), (68, true, 1), (69, true, 1), (71, true, 4), (80, true, 1), (82, true, 1), (83, true, 1), (85, true, 1), (87, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

