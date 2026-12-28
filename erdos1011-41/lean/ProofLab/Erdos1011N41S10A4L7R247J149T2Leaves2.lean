import ProofLab.Erdos1011N41S10A4L7R247J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse2)
    (cert := [(0, true, 13), (6, true, 4), (9, true, 56), (11, true, 13), (13, true, 13), (15, true, 9), (19, true, 4), (24, true, 4), (25, true, 13), (26, true, 13), (27, true, 13), (29, true, 4), (31, true, 3), (32, true, 1), (35, true, 4), (38, true, 65), (42, true, 4), (45, true, 4), (46, true, 61), (47, true, 52), (48, true, 4), (54, true, 4), (57, true, 8), (58, true, 3), (60, true, 1), (61, true, 8), (65, true, 4), (69, true, 5), (70, true, 2), (72, true, 1), (74, true, 2), (75, true, 13), (76, true, 13), (77, true, 13), (78, true, 13), (80, true, 27), (81, true, 9), (82, true, 9), (83, true, 9), (84, true, 4), (85, true, 9), (88, false, 52), (89, false, 65), (91, true, 61)])
    (bcert := [(1132, false, 18), (1133, false, 18), (1134, false, 18), (1164, false, 18), (1165, false, 9), (1166, false, 18), (1196, false, 18), (1198, false, 18), (1260, false, 18), (1261, false, 18), (1262, false, 9), (1292, false, 9), (1293, false, 9), (1294, false, 9), (1324, false, 14), (1326, false, 5), (1380, false, 18), (1381, false, 18), (1382, false, 18), (1384, false, 18), (1385, false, 18), (1388, false, 9), (1389, false, 9), (1390, false, 9), (1396, false, 18), (1397, false, 18), (1398, false, 9), (1400, false, 18), (1401, false, 18), (1412, false, 18), (1413, false, 9), (1414, false, 18), (1416, false, 9), (1417, false, 9), (1420, false, 9), (1422, false, 9), (1444, false, 18), (1446, false, 18), (1448, false, 14), (1452, false, 9), (1454, false, 9), (1460, false, 14), (1462, false, 5), (1464, false, 14), (1508, false, 18), (1509, false, 18), (1510, false, 9), (1512, false, 18), (1513, false, 18), (1516, false, 9), (1517, false, 9), (1524, false, 18), (1525, false, 18), (1526, false, 9), (1528, false, 18), (1540, false, 9), (1541, false, 9), (1542, false, 9), (1544, false, 9), (1572, false, 14), (1574, false, 5), (1576, false, 14), (1580, false, 5), (1588, false, 14), (1636, false, 18), (1637, false, 18), (1638, false, 18), (1640, false, 18), (1641, false, 18), (1644, false, 9), (1645, false, 9), (1646, false, 9), (1652, false, 18), (1653, false, 18), (1654, false, 9), (1656, false, 18), (1657, false, 18), (1668, false, 18), (1669, false, 9), (1670, false, 18), (1672, false, 9), (1673, false, 9), (1676, false, 9), (1678, false, 9), (1700, false, 18), (1702, false, 18), (1704, false, 14), (1708, false, 9), (1710, false, 9), (1716, false, 14), (1718, false, 5), (1720, false, 14), (1764, false, 18), (1765, false, 18), (1766, false, 9), (1768, false, 18), (1769, false, 18), (1772, false, 9), (1773, false, 9), (1780, false, 18), (1781, false, 18), (1782, false, 9), (1784, false, 18), (1796, false, 9), (1797, false, 9), (1798, false, 9), (1800, false, 9), (1828, false, 14), (1830, false, 5), (1832, false, 14), (1836, false, 5), (1844, false, 14), (1892, false, 9), (1893, false, 9), (1894, false, 9), (1896, false, 9), (1897, false, 9), (1908, false, 9), (1909, false, 9), (1912, false, 9), (1924, false, 9), (1926, false, 9), (1956, false, 9), (1958, false, 9), (1960, false, 5), (1972, false, 5), (2020, false, 9), (2021, false, 9), (2024, false, 9), (2036, false, 9), (2084, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse2)
    (cert := [(47, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (88, false, 1), (90, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse2)
    (cert := [(1, true, 12), (2, true, 3), (3, true, 7), (4, true, 12), (5, true, 5), (6, true, 2), (7, true, 7), (8, true, 7), (10, true, 12), (11, true, 2), (12, true, 12), (14, true, 12), (16, true, 7), (17, true, 5), (18, true, 5), (20, true, 12), (21, true, 7), (22, true, 12), (23, true, 2), (28, true, 12), (30, true, 4), (32, true, 8), (35, true, 12), (36, true, 12), (37, true, 58), (39, true, 12), (41, true, 12), (43, true, 10), (45, true, 2), (49, true, 12), (53, true, 12), (55, true, 24), (59, true, 12), (61, true, 14), (62, true, 2), (63, true, 6), (64, true, 2), (66, true, 12), (69, true, 12), (73, true, 12), (74, true, 6), (75, true, 12), (76, true, 7), (78, true, 5), (79, true, 9), (86, true, 12), (89, true, 12), (91, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse2)
    (cert := [(11, true, 5), (23, true, 5), (24, true, 10), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 1), (32, true, 4), (33, true, 2), (34, true, 6), (35, true, 2), (40, true, 85), (42, true, 10), (44, true, 10), (47, true, 5), (49, true, 10), (53, true, 10), (56, true, 20), (58, true, 1), (59, true, 5), (60, true, 4), (62, true, 20), (66, true, 7), (67, true, 3), (68, true, 2), (71, true, 22), (74, true, 5), (88, false, 5), (92, false, 85)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
