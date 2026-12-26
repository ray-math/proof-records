import ProofLab.Erdos1011SparseS8L5MoreR61J37T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse0)
    (cert := [(0, true, 5), (2, true, 7), (3, true, 2), (5, true, 5), (6, true, 7), (9, true, 7), (11, true, 7), (12, true, 7), (15, true, 2), (19, true, 2), (21, true, 7), (23, true, 7), (25, true, 75), (32, true, 2), (36, true, 2), (38, true, 14), (45, true, 14), (47, true, 2), (50, true, 4), (52, true, 5), (53, true, 7), (54, true, 2), (57, true, 7), (58, true, 1), (60, true, 3), (61, true, 5), (64, true, 14), (67, true, 7), (68, true, 7), (69, true, 7), (70, true, 7), (73, true, 28), (81, true, 1), (84, true, 6), (85, true, 7), (86, true, 7), (87, true, 7), (89, false, 75)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse0)
    (cert := [(0, true, 42), (4, true, 42), (6, true, 42), (7, true, 42), (9, true, 42), (10, true, 26), (11, true, 42), (12, true, 28), (16, true, 16), (17, true, 16), (22, true, 42), (23, true, 28), (26, true, 42), (28, true, 376), (32, true, 16), (34, true, 16), (39, true, 70), (46, true, 70), (47, true, 16), (50, true, 34), (52, true, 10), (53, true, 42), (55, true, 16), (57, true, 10), (58, true, 8), (60, true, 42), (61, true, 26), (63, true, 42), (65, true, 14), (66, true, 14), (67, true, 42), (68, true, 28), (70, true, 70), (75, true, 140), (81, true, 8), (84, true, 27), (85, true, 42), (86, true, 42), (89, true, 42), (90, false, 376)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (8, true, 6), (9, true, 8), (11, true, 8), (12, true, 6), (15, true, 6), (16, true, 8), (17, true, 8), (18, true, 2), (19, true, 4), (23, true, 2), (26, true, 8), (27, true, 82), (29, true, 8), (31, true, 14), (35, true, 14), (40, true, 2), (44, true, 2), (48, true, 8), (49, true, 6), (51, true, 28), (54, true, 4), (55, true, 8), (56, true, 2), (59, true, 28), (65, true, 2), (67, true, 2), (71, true, 2), (72, true, 6), (74, true, 8), (76, true, 2), (82, true, 2), (83, true, 5), (85, true, 8), (86, true, 8), (87, true, 8), (89, true, 8), (90, true, 8), (91, false, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R61J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 61 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R61J37t3_sparse0)
    (cert := [(0, true, 8), (3, true, 26), (9, true, 26), (11, true, 26), (12, true, 18), (13, true, 8), (14, true, 24), (16, true, 20), (17, true, 26), (19, true, 18), (20, true, 8), (21, true, 10), (24, true, 8), (26, true, 26), (29, true, 26), (30, true, 10), (32, true, 34), (33, true, 214), (36, true, 44), (37, true, 8), (40, true, 10), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 10), (47, true, 14), (49, true, 30), (50, true, 34), (51, true, 34), (53, true, 4), (55, true, 44), (61, true, 88), (62, true, 8), (63, true, 6), (65, true, 4), (67, true, 10), (71, true, 10), (74, true, 26), (76, true, 12), (77, true, 16), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 5), (83, true, 17), (85, true, 34), (86, true, 34), (87, true, 26), (88, true, 8), (89, true, 26), (90, true, 26), (93, false, 8), (94, false, 8), (95, false, 214)])
    (bcert := [(302, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R61J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

