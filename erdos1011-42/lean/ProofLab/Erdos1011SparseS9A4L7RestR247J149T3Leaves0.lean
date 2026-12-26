import ProofLab.Erdos1011SparseS9A4L7RestR247J149T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l7_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 57 17 0 247 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 57 17 0 247 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l7_R247J149t3_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 1), (31, true, 2)])
    (bcert := [(366, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

