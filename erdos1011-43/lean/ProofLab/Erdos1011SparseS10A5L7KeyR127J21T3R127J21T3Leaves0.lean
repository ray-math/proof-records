import ProofLab.Erdos1011SparseS10A5L7KeyR127J21T3R127J21T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R127J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 127 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R127J21t3_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 22), (10, true, 4), (11, true, 8), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 8), (16, true, 4), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 6), (21, true, 4), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 8), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 4), (30, true, 8), (31, true, 4), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 6), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 6), (41, true, 6), (42, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R127J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

