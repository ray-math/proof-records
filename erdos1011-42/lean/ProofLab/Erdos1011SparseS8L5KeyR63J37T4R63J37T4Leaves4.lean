import ProofLab.Erdos1011SparseS8L5KeyR63J37T4R63J37T4Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse4)
    (cert := [(0, true, 6), (1, true, 4), (2, true, 6), (4, true, 2), (5, true, 2), (7, true, 6), (8, true, 6), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 6), (17, true, 6), (18, true, 6), (25, true, 6), (26, true, 2), (27, true, 28), (29, true, 2), (30, true, 2), (34, true, 6), (40, true, 4), (41, true, 2), (42, true, 2), (44, true, 6), (45, true, 4), (46, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (53, true, 4), (56, true, 6), (58, true, 6), (61, true, 12), (64, true, 2), (67, true, 2), (68, true, 2), (71, true, 1), (74, true, 6), (75, true, 6), (77, true, 12), (79, true, 6), (80, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse4)
    (cert := [(0, true, 68), (1, true, 56), (2, true, 32), (3, true, 15), (6, true, 9), (7, true, 71), (8, true, 62), (10, true, 3), (11, true, 25), (12, true, 25), (13, true, 25), (14, true, 3), (15, true, 3), (16, true, 71), (17, true, 68), (18, true, 68), (21, true, 3), (22, true, 3), (23, true, 3), (25, true, 71), (26, true, 25), (28, true, 68), (29, true, 25), (30, true, 25), (31, true, 3), (32, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 36), (41, true, 43), (42, true, 14), (45, true, 43), (46, true, 50), (47, true, 7), (49, true, 43), (50, true, 43), (51, true, 43), (52, true, 7), (53, true, 53), (57, true, 3), (62, true, 68), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 3), (70, true, 25), (72, true, 9), (73, true, 36), (74, true, 71), (75, true, 68), (76, true, 3), (77, true, 207), (78, false, 3), (79, true, 71), (80, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse4)
    (cert := [(0, true, 1), (1, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (24, true, 9), (33, true, 2), (40, true, 1), (41, true, 1), (43, true, 2), (45, true, 1), (46, true, 1), (50, true, 1), (51, true, 1), (55, true, 2), (58, true, 1), (59, true, 1), (60, true, 4), (71, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (77, true, 1), (78, true, 2), (79, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse4)
    (cert := [(0, true, 20), (1, true, 20), (6, true, 20), (7, true, 20), (11, true, 5), (12, true, 5), (13, true, 5), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 15), (25, true, 20), (26, true, 5), (29, true, 5), (30, true, 5), (35, true, 4), (40, true, 15), (41, true, 5), (42, true, 5), (44, true, 4), (45, true, 15), (46, true, 10), (48, true, 10), (50, true, 5), (51, true, 15), (52, true, 5), (54, true, 10), (56, true, 4), (58, true, 4), (61, true, 12), (62, true, 12), (69, true, 4), (70, true, 1), (72, true, 5), (73, true, 20), (74, true, 20), (75, true, 20), (77, true, 56), (78, true, 35), (79, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

