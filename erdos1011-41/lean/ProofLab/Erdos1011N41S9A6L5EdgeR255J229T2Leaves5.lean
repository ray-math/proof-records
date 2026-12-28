import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse5)
    (cert := [(0, true, 70), (1, true, 36), (2, true, 52), (3, true, 88), (4, true, 88), (5, true, 88), (6, true, 88), (7, true, 88), (8, true, 88), (9, true, 34), (10, true, 34), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 12), (18, true, 6), (19, true, 10), (20, true, 8), (21, true, 2), (22, true, 16), (23, true, 18), (24, true, 12), (25, true, 6), (26, true, 18), (27, true, 18), (28, true, 18), (29, true, 14), (30, true, 4), (32, true, 18), (33, true, 8), (34, true, 10), (37, true, 52), (38, true, 52), (39, true, 52), (40, true, 121), (41, true, 34), (42, true, 35), (43, true, 51), (44, true, 85), (45, true, 68), (46, true, 51), (47, true, 18), (48, true, 1), (49, true, 34), (50, true, 17), (51, true, 17), (52, true, 17), (53, true, 70), (54, true, 70), (55, true, 70), (56, true, 52), (57, true, 52), (58, true, 52), (59, true, 34), (60, true, 18), (61, true, 18), (62, true, 18), (63, true, 18), (64, true, 121), (65, true, 35), (66, true, 156), (67, false, 18), (69, false, 85), (72, false, 18), (73, false, 18), (75, false, 18)])
    (bcert := [(102, false, 17), (108, false, 17), (116, false, 17), (358, false, 17), (374, false, 49), (1380, false, 18), (1381, false, 18), (1382, false, 18), (1384, false, 18), (1385, false, 18), (1388, false, 18), (1396, false, 18), (1400, false, 18), (1412, false, 18), (1413, false, 18), (1414, false, 18), (1416, false, 18), (1417, false, 18), (1420, false, 18), (1428, false, 18), (1432, false, 18), (1444, false, 18), (1445, false, 18), (1446, false, 18), (1448, false, 18), (1449, false, 18), (1452, false, 18), (1460, false, 18), (1464, false, 18), (1476, false, 18), (1477, false, 18), (1478, false, 18), (1480, false, 18), (1481, false, 18), (1484, false, 18), (1492, false, 18), (1496, false, 18), (1508, false, 18), (1509, false, 18), (1510, false, 18), (1512, false, 18), (1513, false, 18), (1516, false, 18), (1524, false, 18), (1528, false, 18), (1540, false, 18), (1541, false, 18), (1542, false, 18), (1544, false, 18), (1545, false, 18), (1548, false, 18), (1556, false, 18), (1560, false, 18), (1572, false, 18), (1573, false, 18), (1574, false, 18), (1576, false, 18), (1577, false, 18), (1580, false, 18), (1588, false, 18), (1592, false, 18), (1604, false, 18), (1605, false, 18), (1606, false, 18), (1608, false, 18), (1609, false, 18), (1612, false, 18), (1620, false, 18), (1624, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse5)
    (cert := [(6, true, 1), (31, true, 1), (35, true, 1), (36, true, 1), (68, false, 1), (75, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
