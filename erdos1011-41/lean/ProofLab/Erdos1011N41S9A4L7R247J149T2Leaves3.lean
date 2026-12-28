import ProofLab.Erdos1011N41S9A4L7R247J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t2_sparse3)
    (cert := [(0, true, 52), (1, true, 22), (2, true, 33), (3, true, 1), (4, true, 1), (5, true, 66), (6, true, 29), (7, true, 31), (8, true, 46), (9, true, 30), (10, true, 30), (11, true, 15), (12, true, 15), (13, true, 15), (14, true, 4), (15, true, 15), (16, true, 30), (17, true, 1), (18, true, 2), (19, true, 1), (20, true, 1), (21, true, 19), (22, true, 4), (23, true, 11), (24, true, 8), (25, true, 60), (26, true, 15), (27, true, 60), (28, true, 31), (29, true, 14), (30, true, 30), (31, true, 15), (32, true, 14), (33, true, 31), (34, true, 6), (35, true, 28), (36, true, 2), (37, true, 36), (38, true, 21), (39, true, 24), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 1), (44, true, 4), (45, true, 30), (46, true, 30), (47, true, 6), (48, true, 15), (49, true, 15), (50, true, 66), (51, true, 81), (52, true, 81), (53, true, 67), (54, true, 30), (55, true, 34), (56, true, 4), (57, true, 6), (58, true, 1), (59, true, 4), (60, true, 6), (61, true, 15), (62, true, 19), (63, true, 15), (64, true, 2), (65, true, 15), (66, true, 1), (67, true, 4), (68, true, 21), (69, true, 60), (70, true, 60)])
    (bcert := [(1132, false, 15), (1133, false, 15), (1134, false, 15), (1164, false, 15), (1165, false, 9), (1166, false, 15), (1196, false, 15), (1198, false, 15), (1260, false, 15), (1261, false, 14), (1262, false, 11), (1292, false, 9), (1293, false, 8), (1294, false, 9), (1380, false, 19), (1381, false, 19), (1382, false, 19), (1384, false, 19), (1385, false, 19), (1396, false, 19), (1397, false, 3), (1398, false, 15), (1400, false, 3), (1401, false, 3), (1412, false, 19), (1413, false, 13), (1414, false, 19), (1416, false, 13), (1417, false, 13), (1444, false, 19), (1446, false, 19), (1448, false, 3), (1460, false, 19), (1462, false, 15), (1464, false, 3), (1508, false, 19), (1509, false, 18), (1510, false, 15), (1512, false, 18), (1513, false, 18), (1524, false, 4), (1525, false, 3), (1528, false, 3), (1540, false, 13), (1541, false, 12), (1542, false, 13), (1544, false, 12), (1572, false, 4), (1576, false, 3), (1588, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
