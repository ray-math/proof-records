import ProofLab.Erdos1011N41S9A5L7R245J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R245J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R245J149t2_sparse0)
    (cert := [(3, true, 4), (4, true, 4), (7, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 2), (14, true, 2), (15, true, 4), (16, true, 4), (17, true, 40), (19, true, 8), (21, true, 2), (24, true, 2), (25, true, 4), (26, true, 2), (27, true, 4), (29, true, 2), (31, true, 2), (32, true, 4), (33, true, 4), (34, true, 2), (36, true, 8), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 8), (45, true, 4), (46, true, 4), (47, true, 4), (49, true, 4), (50, true, 16), (55, true, 1), (58, true, 3), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (70, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R245J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R245J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R245J149t2_sparse0)
    (cert := [(0, true, 46), (1, true, 22), (2, true, 18), (3, true, 6), (4, true, 74), (5, true, 18), (6, true, 28), (7, true, 28), (8, true, 74), (9, true, 74), (10, true, 28), (11, true, 6), (12, true, 34), (13, true, 6), (14, true, 28), (15, true, 10), (18, true, 28), (20, true, 10), (22, true, 28), (23, true, 6), (24, true, 34), (27, true, 68), (28, true, 6), (29, true, 28), (30, true, 34), (32, true, 16), (33, true, 46), (35, true, 6), (37, true, 10), (38, true, 10), (40, true, 10), (43, true, 8), (44, true, 2), (45, true, 10), (48, true, 10), (51, true, 28), (52, true, 16), (53, true, 18), (54, true, 28), (56, true, 10), (57, true, 7), (59, true, 22), (60, true, 74), (61, true, 74), (62, true, 28), (63, true, 28), (64, true, 138), (65, true, 46), (66, true, 46), (67, true, 46), (68, true, 46), (69, true, 46), (70, true, 28)])
    (bcert := [(1126, false, 92), (1132, false, 92), (1133, false, 92), (1134, false, 46), (1142, false, 92), (1158, false, 92), (1164, false, 92), (1165, false, 92), (1166, false, 46), (1190, false, 92), (1196, false, 92), (1198, false, 46), (1206, false, 92), (1254, false, 92), (1260, false, 92), (1261, false, 92), (1262, false, 46), (1270, false, 46), (1286, false, 92), (1292, false, 92), (1293, false, 92), (1294, false, 46), (1318, false, 46), (1324, false, 46), (1334, false, 46), (1380, false, 92), (1381, false, 92), (1382, false, 46), (1384, false, 92), (1385, false, 92), (1388, false, 46), (1389, false, 46), (1396, false, 92), (1397, false, 46), (1398, false, 46), (1400, false, 46), (1401, false, 46), (1412, false, 92), (1413, false, 92), (1414, false, 46), (1416, false, 92), (1417, false, 92), (1420, false, 46), (1421, false, 46), (1444, false, 92), (1446, false, 46), (1448, false, 46), (1452, false, 46), (1460, false, 92), (1462, false, 46), (1464, false, 46), (1508, false, 92), (1509, false, 92), (1510, false, 46), (1512, false, 92), (1513, false, 92), (1516, false, 46), (1517, false, 46), (1524, false, 46), (1525, false, 46), (1528, false, 46), (1529, false, 46), (1540, false, 92), (1541, false, 92), (1542, false, 46), (1544, false, 92), (1545, false, 92), (1548, false, 46), (1549, false, 46), (1572, false, 46), (1576, false, 46), (1588, false, 46), (1592, false, 46)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R245J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
