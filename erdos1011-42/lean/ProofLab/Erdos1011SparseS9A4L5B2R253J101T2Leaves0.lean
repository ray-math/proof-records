import ProofLab.Erdos1011SparseS9A4L5B2R253J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 253 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 253 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R253J101t2_sparse0)
    (cert := [(0, true, 62), (1, true, 30), (2, true, 30), (3, true, 16), (4, true, 11), (5, true, 46), (6, true, 46), (7, true, 46), (8, true, 23), (9, true, 23), (10, true, 46), (11, true, 23), (12, true, 16), (13, true, 16), (14, true, 6), (15, true, 2), (16, true, 12), (17, true, 4), (18, true, 16), (19, true, 8), (20, true, 10), (21, true, 6), (22, true, 16), (23, true, 23), (24, true, 20), (25, true, 18), (26, true, 31), (27, true, 23), (28, true, 31), (29, true, 7), (30, true, 31), (31, true, 46), (32, true, 8), (33, true, 8), (34, true, 46), (35, true, 8), (36, true, 8), (37, true, 46), (38, true, 16), (39, true, 30), (40, true, 46), (41, true, 23), (42, true, 1), (43, true, 37), (44, true, 31), (45, true, 46), (46, true, 46), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 23), (53, true, 62), (54, true, 62), (55, true, 62), (56, true, 16), (57, true, 62), (58, true, 16), (59, true, 16), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 8)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1190, false, 8), (1222, false, 8), (1254, false, 8), (1262, false, 8), (1270, false, 8), (1380, false, 8), (1381, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1396, false, 8), (1412, false, 8), (1413, false, 8), (1416, false, 8), (1417, false, 8), (1444, false, 8), (1445, false, 8), (1448, false, 8), (1449, false, 8), (1476, false, 8), (1477, false, 8), (1480, false, 8), (1508, false, 8), (1516, false, 8), (1524, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

