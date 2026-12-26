import ProofLab.Erdos1011SparseS9A4L5B1R63J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 63 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 63 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R63J37t2_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 6), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

