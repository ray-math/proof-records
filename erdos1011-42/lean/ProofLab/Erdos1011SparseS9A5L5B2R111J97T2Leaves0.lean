import ProofLab.Erdos1011SparseS9A5L5B2R111J97T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R111J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 111 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 111 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R111J97t2_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 2), (7, true, 2), (8, true, 6), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 2), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 4), (30, true, 1), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R111J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

