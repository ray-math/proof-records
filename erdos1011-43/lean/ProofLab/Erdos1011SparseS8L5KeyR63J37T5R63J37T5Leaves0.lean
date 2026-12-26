import ProofLab.Erdos1011SparseS8L5KeyR63J37T5R63J37T5Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 8), (14, true, 2), (19, true, 36), (24, true, 10), (28, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (36, true, 4), (37, true, 2), (38, true, 2), (41, true, 10), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 2), (46, true, 2), (47, true, 18), (53, true, 5), (54, true, 2), (55, true, 2), (56, true, 2), (58, false, 10), (62, false, 10), (63, false, 2), (65, false, 36)])
    (bcert := [(294, false, 6), (300, false, 6), (308, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse0)
    (cert := [(0, true, 8), (1, true, 6), (2, true, 8), (4, true, 2), (7, true, 8), (8, true, 8), (9, true, 10), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 1), (20, true, 50), (21, true, 4), (22, true, 4), (23, true, 4), (25, true, 8), (26, true, 8), (27, true, 42), (29, true, 4), (30, true, 18), (31, true, 4), (33, true, 18), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 14), (39, true, 8), (40, true, 16), (42, true, 9), (44, true, 7), (46, true, 34), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 5), (55, true, 9), (56, true, 8), (57, false, 1), (58, false, 16), (60, false, 42), (62, false, 16), (65, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse0)
    (cert := [(13, true, 1), (17, true, 1), (18, true, 1), (55, true, 1), (57, false, 1), (64, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse0)
    (cert := [(2, true, 1), (3, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (13, true, 5), (15, true, 1), (16, true, 6), (25, true, 1), (26, true, 1), (28, true, 1), (29, true, 1), (31, true, 1), (32, true, 1), (37, true, 1), (38, true, 1), (40, true, 1), (41, true, 1), (42, true, 2), (48, true, 4), (53, true, 1), (55, true, 6), (56, true, 1), (57, false, 5), (58, false, 2), (62, false, 2), (63, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

