import ProofLab.Erdos1011SparseS8L5MoreR61J37T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse1)
    (cert := [(0, true, 16), (1, true, 16), (5, true, 16), (6, true, 16), (7, true, 8), (9, true, 6), (10, true, 6), (12, true, 8), (14, true, 16), (19, true, 16), (20, true, 16), (21, true, 16), (22, true, 6), (23, true, 16), (24, true, 6), (25, true, 112), (29, true, 24), (34, true, 8), (35, true, 16), (36, true, 6), (39, true, 16), (40, true, 4), (41, true, 10), (43, true, 6), (45, true, 4), (47, true, 10), (48, true, 16), (50, true, 24), (51, true, 16), (52, true, 8), (54, true, 24), (58, true, 48), (59, true, 3), (61, true, 9), (63, true, 16), (64, true, 16), (65, true, 16), (66, true, 16), (67, true, 16), (68, true, 16), (72, true, 16), (73, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse1)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (5, true, 16), (6, true, 16), (8, true, 14), (11, true, 14), (12, true, 16), (19, true, 48), (20, true, 16), (21, true, 16), (22, true, 14), (23, true, 16), (24, true, 14), (26, true, 16), (27, true, 16), (30, true, 48), (34, true, 16), (38, true, 14), (39, true, 2), (40, true, 16), (41, true, 2), (42, true, 10), (43, true, 2), (44, true, 12), (45, true, 2), (48, true, 28), (49, true, 16), (51, true, 16), (53, true, 16), (55, true, 32), (59, true, 7), (61, true, 1), (63, true, 16), (64, true, 16), (66, true, 48), (67, true, 16), (68, true, 16), (72, true, 16), (73, true, 16), (74, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse1)
    (cert := [(0, true, 160), (1, true, 160), (4, true, 128), (5, true, 160), (6, true, 160), (8, true, 60), (11, true, 60), (13, true, 32), (20, true, 160), (21, true, 128), (22, true, 60), (23, true, 160), (24, true, 60), (26, true, 160), (28, true, 32), (31, true, 160), (32, true, 160), (33, true, 160), (35, true, 32), (37, true, 60), (39, true, 20), (40, true, 160), (41, true, 40), (43, true, 60), (45, true, 100), (46, true, 80), (47, true, 40), (49, true, 32), (51, true, 32), (53, true, 32), (56, true, 64), (57, true, 128), (60, true, 30), (61, true, 1), (62, true, 49), (63, true, 160), (64, true, 32), (65, true, 160), (67, true, 128), (68, true, 160), (72, true, 160), (73, true, 160), (74, true, 480)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse1)
    (cert := [(15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (70, false, 1), (71, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

