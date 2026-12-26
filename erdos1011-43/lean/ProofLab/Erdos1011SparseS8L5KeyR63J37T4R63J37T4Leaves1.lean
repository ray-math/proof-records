import ProofLab.Erdos1011SparseS8L5KeyR63J37T4R63J37T4Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse1)
    (cert := [(0, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (10, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (21, true, 7), (22, true, 1), (24, true, 1), (25, true, 4), (29, true, 1), (30, true, 1), (31, true, 1), (39, true, 7), (43, true, 3), (44, true, 2), (48, true, 3), (50, true, 2), (52, true, 3), (53, true, 1), (54, true, 1), (56, true, 2), (59, true, 1), (60, true, 1), (62, true, 4), (66, true, 1), (69, true, 1), (70, true, 1), (74, true, 1), (76, true, 1), (79, false, 2), (82, true, 7), (85, false, 5), (87, true, 1), (88, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse1)
    (cert := [(0, true, 10), (3, true, 8), (4, true, 14), (7, true, 12), (8, true, 8), (11, true, 4), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 2), (19, true, 2), (20, true, 6), (21, true, 12), (22, true, 10), (23, true, 5), (24, true, 4), (25, true, 44), (26, true, 4), (27, true, 2), (29, true, 12), (31, true, 3), (36, true, 2), (37, true, 6), (38, true, 2), (40, true, 12), (41, true, 6), (43, true, 6), (45, true, 3), (46, true, 6), (47, true, 6), (50, true, 8), (52, true, 12), (54, true, 12), (55, true, 2), (57, true, 3), (60, true, 3), (63, true, 5), (64, true, 6), (67, true, 2), (68, true, 6), (69, true, 2), (71, true, 3), (72, true, 1), (74, true, 14), (75, true, 10), (77, true, 2), (78, true, 4), (79, false, 3), (81, false, 2), (82, true, 12), (83, true, 6), (84, true, 5), (85, false, 48), (87, true, 12), (88, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse1)
    (cert := [(0, true, 5), (3, true, 2), (4, true, 5), (6, true, 5), (7, true, 5), (9, true, 2), (10, true, 1), (13, true, 3), (14, true, 3), (15, true, 3), (18, true, 15), (21, true, 4), (22, true, 3), (24, true, 3), (25, true, 13), (30, true, 1), (31, true, 5), (33, true, 20), (34, true, 2), (35, true, 5), (41, true, 2), (42, true, 2), (43, true, 5), (44, true, 5), (45, true, 1), (46, true, 9), (49, true, 6), (52, true, 9), (54, true, 6), (57, true, 6), (59, true, 4), (60, true, 2), (64, true, 12), (66, true, 3), (69, true, 3), (70, true, 3), (74, true, 5), (75, true, 5), (76, true, 3), (79, false, 6), (80, false, 15), (82, true, 4), (85, false, 16), (86, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse1)
    (cert := [(1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (10, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (28, true, 8), (32, true, 2), (41, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (51, true, 1), (52, true, 1), (58, true, 2), (61, true, 2), (64, true, 1), (65, true, 3), (73, true, 1), (74, true, 1), (79, false, 2), (82, true, 1), (83, true, 1), (84, true, 1), (86, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

