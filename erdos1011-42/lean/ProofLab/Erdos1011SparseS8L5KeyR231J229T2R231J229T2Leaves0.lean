import ProofLab.Erdos1011SparseS8L5KeyR231J229T2R231J229T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R231J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 231 229 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 231 229 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R231J229t2_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R231J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

