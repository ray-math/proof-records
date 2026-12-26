import ProofLab.Erdos1011SparseS10A5L5KeyR63J37T2R63J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 63 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 63 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R63J37t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 14), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 1), (8, true, 1), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 2), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 2), (19, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

