import ProofLab.Erdos1011SparseS8L5KeyR119J97T3R119J97T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R119J97t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 119 97 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 119 97 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R119J97t3_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 6), (6, true, 3), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 5), (19, true, 2), (20, true, 5), (21, true, 5), (22, true, 4), (23, true, 3), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8)])
    (bcert := [(110, false, 11), (230, false, 3), (232, false, 3), (238, false, 9), (244, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R119J97t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

