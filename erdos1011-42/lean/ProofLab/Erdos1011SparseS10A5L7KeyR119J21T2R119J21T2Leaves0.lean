import ProofLab.Erdos1011SparseS10A5L7KeyR119J21T2R119J21T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R119J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 119 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 119 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R119J21t2_sparse0)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 21), (4, true, 21), (5, true, 21), (6, true, 21), (7, true, 21), (8, true, 91), (9, true, 21), (10, true, 9), (11, true, 18), (12, true, 12), (13, true, 21), (14, true, 9), (15, true, 3), (16, true, 15), (17, true, 12), (18, true, 21), (19, true, 9), (20, true, 21), (21, true, 21), (22, true, 21), (23, true, 21), (24, true, 14), (25, true, 14), (26, true, 21), (27, true, 9), (28, true, 6), (29, true, 12), (30, true, 12), (31, true, 21), (32, true, 21), (33, true, 21), (34, true, 21), (35, true, 21), (36, true, 7), (37, true, 21), (38, true, 21), (39, true, 21), (40, true, 21), (41, true, 21), (42, true, 7), (43, true, 15), (44, true, 41), (45, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

