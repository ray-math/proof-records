import ProofLab.Erdos1011N41S9A4L7R191J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R191J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 191 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 191 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R191J149t2_sparse0)
    (cert := [(0, true, 140), (1, true, 49), (2, true, 73), (3, true, 91), (4, true, 37), (5, true, 18), (6, true, 140), (7, true, 36), (8, true, 128), (9, true, 73), (10, true, 33), (11, true, 73), (12, true, 7), (13, true, 12), (14, true, 40), (15, true, 40), (16, true, 37), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 6), (21, true, 6), (22, true, 37), (23, true, 40), (24, true, 40), (25, true, 37), (26, true, 40), (27, true, 45), (28, true, 45), (29, true, 30), (30, true, 45), (31, true, 45), (32, true, 30), (33, true, 80), (34, true, 55), (35, true, 37), (36, true, 37), (37, true, 36), (38, true, 1), (39, true, 36), (40, true, 1), (41, true, 55), (42, true, 37), (43, true, 55), (44, true, 2), (45, true, 35), (46, true, 37), (47, true, 3), (48, true, 140), (49, true, 140), (50, true, 140), (51, true, 103), (52, true, 73), (53, true, 122), (54, true, 55), (55, true, 55), (56, true, 55), (57, true, 67), (58, true, 55), (59, true, 55), (60, true, 12)])
    (bcert := [(1188, false, 55), (1190, false, 55), (1192, false, 55), (1196, false, 55), (1198, false, 55), (1204, false, 55), (1208, false, 55), (1316, false, 55), (1320, false, 55), (1332, false, 55), (1336, false, 55), (1380, false, 67), (1381, false, 67), (1382, false, 67), (1384, false, 67), (1385, false, 67), (1388, false, 67), (1389, false, 12), (1390, false, 67), (1396, false, 67), (1397, false, 67), (1398, false, 12), (1400, false, 67), (1401, false, 67), (1412, false, 67), (1414, false, 67), (1420, false, 67), (1422, false, 67), (1508, false, 67), (1509, false, 67), (1510, false, 12), (1512, false, 67), (1513, false, 67), (1516, false, 12), (1517, false, 12), (1518, false, 12), (1524, false, 67), (1525, false, 67), (1526, false, 12), (1528, false, 67)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R191J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
