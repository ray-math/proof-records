import ProofLab.Erdos1011SparseS8L5KeyR237J37T2R237J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R237J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 237 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 237 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R237J37t2_sparse0)
    (cert := [(0, true, 36), (1, true, 8), (2, true, 12), (3, true, 2), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 4), (8, true, 18), (9, true, 18), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 2), (14, true, 4), (15, true, 10), (16, true, 22), (17, true, 24), (18, true, 4), (19, true, 4), (20, true, 12), (21, true, 18), (22, true, 4), (23, true, 26), (24, true, 6), (25, true, 24), (26, true, 4), (27, true, 4), (28, true, 12), (29, true, 4), (30, true, 36), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 8), (35, true, 18), (36, true, 1), (37, true, 16), (38, true, 36), (39, true, 20), (40, true, 28), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 16), (46, true, 4), (47, true, 12)])
    (bcert := [(166, false, 16), (180, false, 18), (244, false, 18), (1126, false, 16), (1134, false, 16), (1140, false, 12), (1144, false, 12), (1158, false, 16), (1172, false, 12), (1176, false, 12), (1190, false, 16), (1198, false, 16), (1204, false, 12), (1222, false, 4), (1254, false, 16), (1262, false, 16), (1268, false, 12), (1286, false, 4), (1318, false, 16), (1326, false, 16), (1332, false, 12), (1350, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R237J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

