import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T5R127J101T5Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t5_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t5_sparse2)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 14), (4, true, 28), (5, true, 28), (6, true, 28), (7, true, 28), (8, true, 10), (9, true, 10), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 14), (18, true, 28), (19, true, 28), (20, true, 28), (21, true, 28), (22, true, 28), (23, true, 28), (24, true, 10), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 10), (29, true, 6), (30, true, 4), (31, true, 8), (32, true, 2), (33, true, 10), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 10), (38, true, 8), (39, true, 2), (40, true, 6), (41, true, 4), (42, true, 2), (43, true, 8), (44, true, 28), (45, true, 14), (46, true, 8), (47, true, 2), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 28), (52, true, 14), (53, true, 2), (54, true, 8), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 5), (60, true, 9), (61, true, 28), (62, true, 28), (63, true, 28), (64, true, 28), (65, true, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t5_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

