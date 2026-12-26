import ProofLab.Erdos1011SparseS10A6L5StarKeyR63J37T3R63J37T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R63J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R63J37t3_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 35), (6, true, 1), (7, true, 4), (8, true, 7), (9, true, 7), (10, true, 5), (11, true, 7), (12, true, 5), (13, true, 7), (14, true, 2), (15, true, 3), (16, true, 7), (17, true, 7), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 7), (22, true, 5), (23, true, 7), (24, true, 7), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 7), (29, true, 7), (30, true, 7), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 7), (36, true, 2), (37, true, 3), (38, true, 7), (39, true, 6), (40, true, 2), (41, true, 4), (42, true, 12), (43, true, 9), (44, true, 7), (45, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

