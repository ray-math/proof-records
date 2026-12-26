import ProofLab.Erdos1011SparseS9A4L7RestR247J149T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l7_R247J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 57 17 0 247 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 57 17 0 247 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l7_R247J149t2_sparse0)
    (cert := [(0, true, 6), (1, true, 3), (2, true, 3), (3, true, 5), (4, true, 4), (5, true, 2), (6, true, 5), (7, true, 4), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 4), (14, true, 2), (15, true, 1), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 4), (20, true, 4), (21, true, 2), (22, true, 1), (23, true, 2), (24, true, 3), (25, true, 1), (26, true, 3), (27, true, 1), (28, true, 2), (29, true, 3), (30, true, 3), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 1), (35, true, 4), (36, true, 1), (37, true, 4), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 2), (42, true, 5), (43, true, 6), (44, true, 6), (45, true, 1), (46, true, 4), (47, true, 2), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1385, false, 1), (1396, false, 1), (1412, false, 1), (1414, false, 1), (1444, false, 1), (1446, false, 1), (1460, false, 1), (1508, false, 1), (1509, false, 1), (1512, false, 1), (1513, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

