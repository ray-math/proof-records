import ProofLab.Erdos1011SparseS8L5KeyR63J37T5R63J37T5Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse2)
    (cert := [(15, true, 1), (20, true, 1), (21, true, 1), (70, true, 1), (73, false, 1), (74, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse2)
    (cert := [(0, true, 346), (1, true, 56), (2, true, 36), (3, true, 56), (6, true, 56), (7, true, 56), (8, true, 38), (10, true, 10), (11, true, 10), (13, true, 10), (16, true, 346), (17, true, 346), (18, true, 290), (26, true, 10), (27, true, 10), (29, true, 10), (31, true, 56), (32, true, 28), (37, true, 46), (38, true, 46), (39, true, 12), (40, true, 84), (42, true, 26), (43, true, 46), (44, true, 32), (46, true, 20), (48, true, 46), (49, true, 46), (50, true, 12), (51, true, 20), (52, true, 84), (55, true, 56), (56, true, 28), (57, true, 178), (65, true, 10), (67, true, 37), (69, true, 290), (70, true, 346), (71, true, 20), (73, true, 692), (74, false, 374)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t5_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 5 ++ [⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t5_sparse2)
    (cert := [(0, true, 140), (1, true, 70), (4, true, 70), (5, true, 30), (6, true, 130), (7, true, 100), (9, true, 10), (10, true, 50), (11, true, 50), (12, true, 10), (13, true, 50), (14, true, 10), (19, true, 130), (20, true, 130), (21, true, 130), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 50), (27, true, 50), (28, true, 10), (29, true, 50), (30, true, 10), (31, true, 52), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 80), (38, true, 80), (39, true, 20), (41, true, 52), (43, true, 60), (44, true, 120), (45, true, 10), (46, true, 80), (47, true, 20), (48, true, 90), (49, true, 90), (51, true, 100), (53, true, 52), (54, true, 10), (55, true, 52), (58, true, 78), (59, true, 26), (60, true, 78), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 37), (66, true, 13), (68, true, 15), (69, true, 140), (70, true, 140), (71, true, 130), (72, true, 10), (74, true, 338)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

