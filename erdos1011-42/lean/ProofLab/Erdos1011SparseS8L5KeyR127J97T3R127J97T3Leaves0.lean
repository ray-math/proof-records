import ProofLab.Erdos1011SparseS8L5KeyR127J97T3R127J97T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J97t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 97 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 97 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J97t3_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 1), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 2), (14, true, 2), (15, true, 1), (16, true, 3), (17, true, 3), (18, true, 1), (19, true, 2), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3)])
    (bcert := [(230, false, 1), (232, false, 1), (236, false, 1), (238, false, 1), (244, false, 1), (246, false, 1), (248, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J97t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

