import ProofLab.Erdos1011SparseS9A5L7B2R247J149T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l7_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 57 16 0 247 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 57 16 0 247 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l7_R247J149t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 6), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 2), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 1), (27, true, 3), (28, true, 2), (29, true, 2)])
    (bcert := [(172, false, 1), (358, false, 1), (366, false, 4), (396, false, 7), (428, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

