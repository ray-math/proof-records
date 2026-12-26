import ProofLab.Erdos1011SparseS10A6L5StarKeyR1023J485T1R1023J485T1Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R1023J485t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 1023 485 1 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 1023 485 1 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R1023J485t1_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 2), (20, true, 8), (21, true, 4), (22, true, 9), (23, true, 7), (24, true, 1), (25, true, 7), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2)])
    (bcert := [(102, false, 2), (108, false, 2), (116, false, 2), (612, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R1023J485t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

