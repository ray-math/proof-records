import ProofLab.Erdos1011SparseS8L5KeyR255J225T1R255J225T1Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R255J225t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 255 225 1 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 255 225 1 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R255J225t1_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2)])
    (bcert := [(102, false, 2), (104, false, 2), (108, false, 2), (110, false, 2), (116, false, 2), (118, false, 2), (120, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R255J225t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

