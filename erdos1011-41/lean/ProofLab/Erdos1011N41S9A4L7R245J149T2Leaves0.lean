import ProofLab.Erdos1011N41S9A4L7R245J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R245J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 245 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 245 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R245J149t2_sparse0)
    (cert := [(0, true, 14), (1, true, 6), (2, true, 11), (3, true, 12), (4, true, 8), (5, true, 11), (6, true, 10), (7, true, 8), (8, true, 3), (9, true, 5), (10, true, 8), (11, true, 8), (12, true, 1), (13, true, 1), (14, true, 8), (15, true, 8), (16, true, 5), (17, true, 3), (18, true, 2), (19, true, 7), (20, true, 9), (21, true, 2), (22, true, 6), (23, true, 3), (24, true, 5), (25, true, 9), (26, true, 7), (27, true, 8), (28, true, 8), (29, true, 5), (30, true, 3), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 1), (35, true, 2), (36, true, 1), (37, true, 2), (38, true, 4), (39, true, 12), (40, true, 14), (41, true, 14), (42, true, 4), (43, true, 8), (44, true, 5), (45, true, 1), (46, true, 1), (47, true, 2), (48, true, 1), (49, true, 2), (50, true, 1), (51, true, 2), (52, true, 1), (53, true, 2), (54, true, 2), (55, true, 1), (56, true, 3), (57, true, 2)])
    (bcert := [(1126, false, 4), (1132, false, 3), (1133, false, 3), (1134, false, 2), (1142, false, 4), (1158, false, 4), (1164, false, 3), (1166, false, 2), (1190, false, 4), (1196, false, 3), (1198, false, 2), (1206, false, 3), (1254, false, 4), (1260, false, 3), (1261, false, 3), (1262, false, 2), (1270, false, 2), (1286, false, 1), (1318, false, 1), (1334, false, 1), (1380, false, 3), (1381, false, 3), (1382, false, 2), (1384, false, 3), (1385, false, 3), (1388, false, 1), (1389, false, 1), (1396, false, 3), (1397, false, 1), (1398, false, 2), (1400, false, 1), (1401, false, 1), (1412, false, 3), (1414, false, 2), (1420, false, 1), (1444, false, 3), (1446, false, 2), (1452, false, 1), (1460, false, 2), (1462, false, 1), (1508, false, 3), (1509, false, 3), (1510, false, 2), (1512, false, 3), (1513, false, 3), (1516, false, 1), (1517, false, 1), (1524, false, 1), (1525, false, 1), (1528, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R245J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
