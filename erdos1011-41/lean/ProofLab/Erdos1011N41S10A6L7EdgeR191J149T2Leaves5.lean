import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse5)
    (cert := [(27, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (86, false, 1), (87, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse5)
    (cert := [(0, true, 162), (1, true, 90), (2, true, 162), (3, true, 90), (4, true, 30), (5, true, 168), (6, true, 120), (7, true, 96), (8, true, 96), (9, true, 96), (10, true, 90), (11, true, 162), (12, true, 42), (13, true, 6), (14, true, 6), (15, true, 36), (16, true, 36), (17, true, 42), (18, true, 6), (19, true, 30), (20, true, 18), (21, true, 72), (22, true, 90), (23, true, 32), (24, true, 6), (25, true, 192), (26, true, 90), (28, true, 96), (29, true, 90), (30, true, 132), (31, true, 90), (35, true, 32), (36, true, 32), (37, true, 48), (38, true, 42), (39, true, 90), (40, true, 32), (41, true, 90), (42, true, 66), (43, true, 84), (44, true, 30), (45, true, 42), (46, true, 42), (47, true, 96), (48, true, 48), (49, true, 42), (50, true, 24), (51, true, 6), (52, true, 26), (53, true, 32), (54, true, 32), (55, true, 32), (56, true, 26), (57, true, 96), (58, true, 24), (59, true, 32), (60, true, 24), (61, true, 24), (62, true, 32), (63, true, 30), (64, true, 58), (65, true, 64), (66, true, 32), (67, true, 13), (68, true, 162), (69, true, 156), (70, true, 162), (71, true, 162), (72, true, 90), (73, true, 132), (74, true, 24), (75, true, 24), (76, true, 24), (77, true, 24), (78, true, 30), (79, true, 66), (80, true, 30), (81, true, 30), (82, true, 30), (83, true, 36), (84, true, 6), (86, true, 318), (87, false, 38), (88, false, 192)])
    (bcert := [(1188, false, 66), (1190, false, 66), (1192, false, 66), (1196, false, 66), (1198, false, 66), (1204, false, 66), (1206, false, 36), (1208, false, 66), (1316, false, 66), (1318, false, 36), (1320, false, 60), (1324, false, 36), (1326, false, 36), (1332, false, 60), (1334, false, 30), (1336, false, 60), (1380, false, 102), (1381, false, 102), (1382, false, 102), (1384, false, 102), (1385, false, 102), (1388, false, 102), (1389, false, 72), (1390, false, 102), (1396, false, 102), (1397, false, 102), (1398, false, 72), (1400, false, 102), (1401, false, 102), (1412, false, 102), (1413, false, 30), (1414, false, 102), (1416, false, 30), (1417, false, 30), (1420, false, 102), (1421, false, 30), (1422, false, 102), (1444, false, 36), (1446, false, 36), (1448, false, 36), (1452, false, 36), (1454, false, 36), (1460, false, 36), (1462, false, 6), (1464, false, 36), (1508, false, 102), (1509, false, 96), (1510, false, 72), (1512, false, 96), (1513, false, 96), (1516, false, 72), (1517, false, 66), (1518, false, 72), (1524, false, 96), (1525, false, 96), (1526, false, 66), (1528, false, 96), (1529, false, 96), (1540, false, 36), (1541, false, 30), (1542, false, 36), (1544, false, 30), (1545, false, 30), (1548, false, 36), (1549, false, 30), (1550, false, 36), (1572, false, 36), (1574, false, 6), (1576, false, 30), (1580, false, 6), (1582, false, 6), (1588, false, 30), (1592, false, 30), (1636, false, 102), (1637, false, 102), (1638, false, 102), (1640, false, 102), (1641, false, 102), (1644, false, 102), (1645, false, 72), (1646, false, 102), (1652, false, 102), (1653, false, 102), (1654, false, 72), (1656, false, 102), (1657, false, 102), (1668, false, 102), (1669, false, 30), (1670, false, 102), (1672, false, 30), (1673, false, 30), (1676, false, 102), (1677, false, 30), (1678, false, 102), (1700, false, 36), (1702, false, 36), (1704, false, 36), (1708, false, 36), (1710, false, 36), (1716, false, 36), (1718, false, 6), (1720, false, 36), (1764, false, 102), (1765, false, 96), (1766, false, 72), (1768, false, 96), (1769, false, 96), (1772, false, 72), (1773, false, 66), (1774, false, 72), (1780, false, 96), (1781, false, 96), (1782, false, 66), (1784, false, 96), (1785, false, 96), (1796, false, 36), (1797, false, 30), (1798, false, 36), (1800, false, 30), (1801, false, 30), (1804, false, 36), (1805, false, 30), (1806, false, 36), (1828, false, 36), (1830, false, 6), (1832, false, 30), (1836, false, 6), (1838, false, 6), (1844, false, 30), (1848, false, 30), (1892, false, 72), (1893, false, 72), (1894, false, 72), (1896, false, 72), (1897, false, 72), (1900, false, 72), (1901, false, 42), (1902, false, 72), (1908, false, 72), (1909, false, 72), (1910, false, 42), (1912, false, 72), (1913, false, 72), (1924, false, 72), (1926, false, 72), (1932, false, 72), (1934, false, 72), (1956, false, 6), (1958, false, 6), (1960, false, 6), (1964, false, 6), (1966, false, 6), (1972, false, 6), (1976, false, 6), (2020, false, 72), (2021, false, 66), (2022, false, 42), (2024, false, 66), (2025, false, 66), (2028, false, 42), (2029, false, 36), (2030, false, 42), (2036, false, 66), (2037, false, 66), (2038, false, 36), (2040, false, 66), (2041, false, 66), (2052, false, 6), (2054, false, 6), (2060, false, 6), (2062, false, 6), (2084, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
