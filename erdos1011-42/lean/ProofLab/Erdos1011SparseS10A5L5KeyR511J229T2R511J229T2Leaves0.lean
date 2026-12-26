import ProofLab.Erdos1011SparseS10A5L5KeyR511J229T2R511J229T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R511J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 511 229 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 511 229 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R511J229t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 9), (16, true, 1), (17, true, 10), (18, true, 3), (19, true, 4), (20, true, 3), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 1), (30, true, 2), (31, true, 4), (32, true, 1), (33, true, 4), (34, true, 10), (35, true, 3), (36, true, 10), (37, true, 3), (38, true, 5), (39, true, 10), (40, true, 10), (41, true, 5), (42, true, 5), (43, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R511J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

