import ProofLab.Erdos1011SparseS8L5KeyR231J229T3R231J229T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R231J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 231 229 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 231 229 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R231J229t3_sparse0)
    (cert := [(0, true, 4), (1, true, 6), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 2), (7, true, 4), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 4), (17, true, 4), (18, true, 2), (19, true, 5), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 2), (27, true, 4), (28, true, 4)])
    (bcert := [(102, false, 10), (110, false, 16), (118, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R231J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

