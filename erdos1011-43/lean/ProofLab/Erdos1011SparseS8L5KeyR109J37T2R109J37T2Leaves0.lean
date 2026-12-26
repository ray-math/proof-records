import ProofLab.Erdos1011SparseS8L5KeyR109J37T2R109J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R109J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 109 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 109 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R109J37t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 2), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 1), (8, true, 3), (9, true, 1), (10, true, 3), (11, true, 3), (12, true, 1), (13, true, 3), (14, true, 1), (15, true, 2), (16, true, 2), (17, true, 1), (18, true, 3), (19, true, 3), (20, true, 2), (21, true, 3), (22, true, 3), (23, true, 2), (24, true, 3)])
    (bcert := [(182, false, 1), (308, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R109J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

