import ProofLab.Erdos1011SparseS8L5MoreR61J37T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t4_sparse0)
    (cert := [(0, true, 7), (2, true, 7), (3, true, 2), (4, true, 5), (5, true, 7), (9, true, 7), (11, true, 7), (12, true, 7), (14, true, 2), (15, true, 2), (17, true, 7), (18, true, 7), (20, true, 75), (24, true, 2), (25, true, 2), (29, true, 14), (33, true, 14), (36, true, 2), (39, true, 6), (41, true, 3), (42, true, 7), (44, true, 2), (46, true, 3), (47, true, 1), (48, true, 7), (49, true, 5), (51, true, 14), (54, true, 7), (56, true, 7), (58, true, 7), (59, true, 7), (61, true, 28), (67, true, 2), (68, true, 5), (70, true, 7), (71, true, 7), (72, true, 5), (74, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t4_sparse0)
    (cert := [(0, true, 42), (1, true, 42), (7, true, 42), (9, true, 42), (10, true, 26), (11, true, 42), (12, true, 28), (13, true, 16), (15, true, 8), (16, true, 8), (17, true, 28), (18, true, 42), (21, true, 42), (22, true, 376), (24, true, 16), (25, true, 16), (30, true, 70), (35, true, 70), (36, true, 16), (39, true, 18), (41, true, 26), (42, true, 42), (43, true, 16), (46, true, 18), (48, true, 26), (49, true, 42), (50, true, 14), (52, true, 14), (53, true, 42), (54, true, 42), (55, true, 28), (58, true, 70), (63, true, 140), (67, true, 16), (68, true, 19), (70, true, 42), (71, true, 42), (72, true, 42), (74, true, 42), (75, false, 376)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (8, true, 4), (9, true, 4), (11, true, 4), (12, true, 2), (14, true, 2), (15, true, 2), (18, true, 2), (19, true, 4), (21, true, 4), (23, true, 4), (24, true, 2), (26, true, 2), (27, true, 36), (31, true, 6), (32, true, 4), (34, true, 2), (37, true, 2), (39, true, 4), (41, true, 2), (42, true, 2), (45, true, 2), (46, true, 2), (48, true, 4), (49, true, 2), (53, true, 6), (56, true, 6), (60, true, 6), (65, true, 12), (67, true, 2), (68, true, 1), (70, true, 4), (71, true, 4), (72, true, 4), (74, true, 4), (75, true, 4), (76, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 4 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t4_sparse0)
    (cert := [(0, true, 40), (1, true, 40), (6, true, 24), (9, true, 40), (11, true, 40), (14, true, 30), (15, true, 10), (16, true, 20), (17, true, 8), (18, true, 8), (21, true, 40), (23, true, 24), (24, true, 30), (26, true, 30), (28, true, 40), (30, true, 16), (32, true, 16), (37, true, 10), (38, true, 20), (39, true, 20), (40, true, 40), (41, true, 10), (44, true, 10), (45, true, 20), (46, true, 30), (48, true, 40), (50, true, 16), (54, true, 16), (57, true, 16), (62, true, 16), (64, true, 40), (66, true, 11), (67, true, 8), (69, true, 1), (70, true, 40), (71, true, 16), (72, true, 40), (74, true, 40), (75, true, 24), (76, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

