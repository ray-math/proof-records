import ProofLab.Erdos1011SparseS8L5KeyR63J37T6R63J37T6Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t6_sparse0)
    (cert := [(0, true, 10), (1, true, 3), (4, true, 5), (6, true, 2), (7, true, 3), (8, true, 9), (9, true, 6), (10, true, 13), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 39), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 9), (27, true, 4), (28, true, 9), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 9), (34, true, 9), (35, true, 4), (37, true, 17), (38, true, 5), (39, true, 9), (40, true, 9), (41, true, 4), (42, true, 1), (43, true, 10), (44, true, 10), (45, true, 2), (46, true, 9), (47, true, 13), (48, true, 1), (49, true, 22), (53, true, 31), (55, true, 13), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 11), (64, true, 10), (65, true, 49), (66, true, 9), (67, true, 1), (68, false, 39), (69, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t6_sparse0)
    (cert := [(14, true, 1), (18, true, 1), (19, true, 1), (65, true, 1), (68, false, 1), (69, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 6 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t6_sparse0)
    (cert := [(0, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (9, true, 18), (10, true, 24), (15, true, 18), (16, true, 18), (17, true, 5), (26, true, 5), (33, true, 18), (34, true, 18), (35, true, 6), (36, true, 5), (39, true, 18), (40, true, 18), (41, true, 6), (43, true, 18), (44, true, 18), (45, true, 6), (46, true, 5), (50, true, 5), (51, true, 3), (52, true, 13), (54, true, 18), (56, true, 13), (62, true, 5), (63, true, 16), (65, true, 18), (68, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

