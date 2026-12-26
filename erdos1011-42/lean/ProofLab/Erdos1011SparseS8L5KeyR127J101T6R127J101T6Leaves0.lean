import ProofLab.Erdos1011SparseS8L5KeyR127J101T6R127J101T6Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t6_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 1), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

