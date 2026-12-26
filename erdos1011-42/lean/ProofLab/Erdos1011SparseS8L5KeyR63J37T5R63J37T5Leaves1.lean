import ProofLab.Erdos1011SparseS8L5KeyR63J37T5R63J37T5Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse1)
    (cert := [(35, true, 1), (44, true, 1), (45, true, 1), (47, true, 1), (79, false, 1), (81, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse1)
    (cert := [(2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (16, true, 14), (28, true, 2), (30, true, 2), (35, true, 1), (39, true, 2), (40, true, 2), (41, true, 16), (42, true, 2), (43, true, 3), (44, true, 3), (45, true, 1), (48, true, 2), (49, true, 2), (53, true, 2), (54, true, 2), (58, true, 4), (61, true, 4), (63, true, 8), (71, true, 2), (73, true, 16), (74, true, 2), (76, false, 14), (77, false, 4), (79, false, 1), (80, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse1)
    (cert := [(0, true, 12), (1, true, 5), (4, true, 8), (6, true, 3), (7, true, 13), (8, true, 10), (10, true, 1), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 1), (15, true, 1), (16, true, 12), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 1), (27, true, 1), (29, true, 12), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (36, true, 13), (37, true, 13), (38, true, 13), (39, true, 6), (40, true, 9), (46, true, 12), (48, true, 6), (49, true, 9), (51, true, 3), (52, true, 3), (53, true, 9), (54, true, 6), (55, true, 7), (58, true, 12), (59, true, 1), (60, true, 12), (63, true, 12), (64, true, 12), (65, true, 1), (66, true, 4), (67, true, 1), (68, true, 1), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 12), (73, true, 25), (74, true, 12), (75, true, 1), (76, false, 12), (77, false, 12), (78, false, 1), (79, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse1)
    (cert := [(0, true, 1), (1, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (16, true, 7), (17, true, 1), (18, true, 1), (19, true, 8), (29, true, 1), (30, true, 1), (39, true, 1), (40, true, 1), (46, true, 2), (49, true, 1), (50, true, 1), (53, true, 1), (54, true, 1), (56, true, 1), (57, true, 1), (60, true, 2), (62, true, 4), (71, true, 1), (72, true, 1), (73, true, 8), (74, true, 1), (76, false, 7), (77, false, 2), (78, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

