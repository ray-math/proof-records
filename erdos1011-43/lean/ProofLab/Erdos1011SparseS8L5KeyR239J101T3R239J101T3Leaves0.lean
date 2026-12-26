import ProofLab.Erdos1011SparseS8L5KeyR239J101T3R239J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R239J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 239 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R239J101t3_sparse0)
    (cert := [(0, true, 70), (1, true, 52), (2, true, 52), (3, true, 52), (4, true, 26), (5, true, 26), (6, true, 70), (7, true, 18), (8, true, 18), (9, true, 8), (10, true, 70), (11, true, 18), (12, true, 52), (13, true, 26), (14, true, 18), (15, true, 70), (16, true, 70), (17, true, 18), (18, true, 16), (19, true, 2), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 16), (24, true, 2), (25, true, 52), (26, true, 26), (27, true, 18), (28, true, 14), (29, true, 4), (30, true, 16), (31, true, 2), (32, true, 26), (33, true, 52), (34, true, 39), (35, true, 70), (36, true, 70), (37, true, 70), (38, true, 62), (39, true, 52), (40, true, 18)])
    (bcert := [(118, false, 8), (244, false, 8), (246, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R239J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

