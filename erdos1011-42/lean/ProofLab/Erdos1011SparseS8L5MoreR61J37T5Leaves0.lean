import ProofLab.Erdos1011SparseS8L5MoreR61J37T5Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t5_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (15, true, 2), (16, true, 2), (21, true, 24), (27, true, 4), (31, true, 4), (35, true, 2), (37, true, 2), (39, true, 2), (42, true, 2), (45, true, 2), (46, true, 2), (48, true, 4), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (56, true, 10), (62, true, 2), (63, true, 1), (64, true, 2), (65, true, 2), (66, true, 2), (68, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t5_sparse0)
    (cert := [(0, true, 24), (3, true, 24), (5, true, 24), (6, true, 8), (8, true, 24), (9, true, 24), (12, true, 18), (13, true, 18), (16, true, 8), (17, true, 8), (22, true, 24), (24, true, 18), (25, true, 18), (29, true, 16), (32, true, 16), (33, true, 6), (34, true, 12), (35, true, 18), (36, true, 6), (37, true, 6), (39, true, 12), (41, true, 18), (42, true, 6), (43, true, 6), (45, true, 24), (46, true, 6), (47, true, 8), (49, true, 8), (50, true, 16), (53, true, 16), (55, true, 16), (58, true, 24), (60, true, 5), (61, true, 4), (62, true, 3), (64, true, 24), (65, true, 16), (68, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 5 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t5_sparse0)
    (cert := [(2, true, 24), (5, true, 24), (7, true, 8), (8, true, 24), (9, true, 16), (11, true, 14), (14, true, 14), (15, true, 8), (16, true, 8), (18, true, 8), (19, true, 24), (20, true, 24), (23, true, 8), (24, true, 6), (26, true, 14), (27, true, 8), (28, true, 8), (30, true, 16), (33, true, 14), (35, true, 10), (38, true, 4), (39, true, 24), (40, true, 10), (41, true, 4), (42, true, 16), (44, true, 16), (46, true, 6), (48, true, 16), (50, true, 16), (54, true, 16), (57, true, 16), (58, true, 16), (59, true, 8), (60, true, 7), (62, true, 1), (63, true, 4), (64, true, 24), (65, true, 24), (66, true, 24), (67, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

