import ProofLab.Erdos1011SparseS8L5MoreR61J37T3Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse2)
    (cert := [(0, true, 138), (1, true, 54), (2, true, 84), (4, true, 126), (5, true, 66), (6, true, 12), (7, true, 12), (8, true, 66), (9, true, 6), (10, true, 60), (11, true, 12), (12, true, 42), (17, true, 12), (18, true, 12), (19, true, 60), (20, true, 138), (21, true, 126), (22, true, 12), (23, true, 126), (24, true, 126), (25, true, 126), (26, true, 12), (27, true, 66), (28, true, 66), (29, true, 12), (30, true, 42), (31, true, 12), (32, true, 12), (33, true, 12), (34, true, 12), (36, true, 42), (38, true, 66), (39, true, 12), (41, true, 126), (42, true, 60), (43, true, 6), (44, true, 66), (45, true, 120), (47, true, 6), (48, true, 66), (50, true, 42), (51, true, 54), (53, true, 42), (54, true, 84), (55, true, 84), (57, true, 12), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 16), (62, true, 34), (63, true, 13), (65, true, 138), (66, true, 138), (67, true, 126), (68, true, 12), (69, true, 126), (70, true, 126), (71, true, 126), (72, false, 12), (73, true, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse2)
    (cert := [(0, true, 48), (1, true, 48), (3, true, 32), (4, true, 48), (5, true, 16), (8, true, 20), (9, true, 16), (10, true, 4), (13, true, 16), (14, true, 32), (15, true, 48), (16, true, 48), (23, true, 48), (24, true, 48), (25, true, 48), (27, true, 20), (28, true, 20), (30, true, 16), (35, true, 16), (37, true, 20), (40, true, 24), (42, true, 8), (43, true, 36), (44, true, 20), (46, true, 48), (47, true, 8), (48, true, 12), (49, true, 16), (51, true, 16), (52, true, 16), (54, true, 16), (55, true, 16), (56, true, 32), (61, true, 10), (63, true, 3), (64, true, 11), (65, true, 48), (66, true, 48), (67, true, 48), (69, true, 48), (70, true, 48), (71, true, 48), (72, true, 128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

