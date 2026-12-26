import ProofLab.Erdos1011SparseS8L5KeyR111J37T3R111J37T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J37t3_sparse0)
    (cert := [(0, true, 13), (1, true, 1), (2, true, 11), (3, true, 3), (4, true, 11), (5, true, 10), (6, true, 3), (7, true, 9), (8, true, 5), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 8), (15, true, 8), (16, true, 2), (17, true, 13), (18, true, 5), (19, true, 6), (20, true, 11), (21, true, 5), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 8), (26, true, 2), (27, true, 6), (28, true, 6), (29, true, 2), (30, true, 13), (31, true, 4), (32, true, 7), (33, true, 13), (34, true, 3), (35, true, 8), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 1), (40, true, 7), (41, true, 8), (42, true, 13), (43, true, 10), (44, true, 11), (45, true, 2)])
    (bcert := [(118, false, 8), (180, false, 8), (292, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

