import ProofLab.Erdos1011SparseS8L5KeyR237J101T2R237J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R237J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 237 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 237 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R237J101t2_sparse0)
    (cert := [(0, true, 38), (1, true, 28), (2, true, 14), (3, true, 14), (4, true, 28), (5, true, 38), (6, true, 4), (7, true, 28), (8, true, 14), (9, true, 28), (10, true, 14), (11, true, 38), (12, true, 10), (13, true, 28), (14, true, 38), (15, true, 38), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 8), (20, true, 2), (21, true, 28), (22, true, 14), (23, true, 8), (24, true, 2), (25, true, 10), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 28), (30, true, 14), (31, true, 21), (32, true, 38), (33, true, 34), (34, true, 38), (35, true, 38), (36, true, 28), (37, true, 10), (38, true, 10), (39, true, 10)])
    (bcert := [(110, false, 14), (230, false, 4), (238, false, 14), (244, false, 4), (246, false, 46), (1126, false, 10), (1134, false, 10), (1158, false, 10), (1190, false, 10), (1222, false, 10), (1254, false, 10), (1262, false, 10), (1286, false, 10), (1318, false, 10), (1350, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R237J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

