import ProofLab.Erdos1011SparseS8L5KeyR125J37T4R125J37T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t4_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 4), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 3)])
    (bcert := [(246, false, 2), (294, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

