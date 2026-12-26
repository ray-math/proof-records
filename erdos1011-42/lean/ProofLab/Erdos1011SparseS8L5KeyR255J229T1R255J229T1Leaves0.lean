import ProofLab.Erdos1011SparseS8L5KeyR255J229T1R255J229T1Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R255J229t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 255 229 1 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 255 229 1 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R255J229t1_sparse0)
    (cert := [(0, true, 18), (1, true, 14), (2, true, 14), (3, true, 18), (4, true, 14), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 14), (18, true, 7), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 14), (29, true, 4)])
    (bcert := [(102, false, 14), (108, false, 14), (110, false, 10), (116, false, 14), (118, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R255J229t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

