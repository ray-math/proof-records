import ProofLab.Erdos1011N41S10A5L7R191J149T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t2_sparse4)
    (cert := [(0, true, 77), (1, true, 44), (2, true, 66), (3, true, 22), (4, true, 77), (5, true, 44), (6, true, 77), (7, true, 44), (8, true, 44), (9, true, 11), (10, true, 11), (11, true, 11), (12, true, 44), (13, true, 44), (14, true, 28), (20, true, 28), (21, true, 44), (22, true, 44), (23, true, 44), (24, true, 44), (25, true, 44), (26, true, 44), (27, true, 28), (28, true, 24), (29, true, 4), (30, true, 11), (31, true, 33), (32, true, 44), (33, true, 16), (34, true, 12), (35, true, 44), (36, true, 11), (37, true, 11), (38, true, 33), (39, true, 33), (40, true, 44), (41, true, 44), (42, true, 44), (43, true, 22), (44, true, 20), (45, true, 8), (46, true, 16), (47, true, 12), (48, true, 28), (49, true, 12), (50, true, 16), (51, true, 22), (52, true, 28), (53, true, 33), (54, true, 16), (55, true, 12), (56, true, 14), (57, true, 8), (58, true, 77), (59, true, 77), (60, true, 77), (61, true, 77), (62, true, 44), (63, true, 88), (64, true, 11), (65, true, 11), (66, true, 22), (67, true, 22), (68, true, 33), (69, true, 33), (70, true, 33), (71, true, 22), (72, true, 22), (73, true, 11), (75, false, 11), (76, false, 11), (79, true, 44), (80, true, 88), (81, true, 44)])
    (bcert := [(1188, false, 55), (1190, false, 55), (1192, false, 55), (1196, false, 55), (1198, false, 55), (1204, false, 55), (1206, false, 33), (1208, false, 55), (1316, false, 55), (1318, false, 33), (1320, false, 55), (1324, false, 22), (1326, false, 22), (1332, false, 55), (1334, false, 33), (1336, false, 55), (1380, false, 55), (1381, false, 55), (1382, false, 55), (1384, false, 55), (1385, false, 55), (1388, false, 55), (1389, false, 22), (1390, false, 55), (1396, false, 55), (1397, false, 55), (1398, false, 33), (1400, false, 55), (1401, false, 55), (1412, false, 55), (1413, false, 22), (1414, false, 55), (1416, false, 22), (1417, false, 22), (1420, false, 55), (1421, false, 22), (1422, false, 55), (1444, false, 22), (1446, false, 22), (1448, false, 22), (1452, false, 22), (1454, false, 22), (1460, false, 22), (1464, false, 22), (1508, false, 55), (1509, false, 55), (1510, false, 33), (1512, false, 55), (1513, false, 55), (1516, false, 22), (1517, false, 22), (1518, false, 22), (1524, false, 55), (1525, false, 55), (1526, false, 33), (1528, false, 55), (1529, false, 55), (1540, false, 22), (1541, false, 22), (1542, false, 22), (1544, false, 22), (1545, false, 22), (1548, false, 22), (1549, false, 22), (1550, false, 22), (1572, false, 22), (1576, false, 22), (1588, false, 22), (1592, false, 22), (1636, false, 66), (1637, false, 66), (1638, false, 66), (1640, false, 66), (1641, false, 66), (1644, false, 66), (1645, false, 33), (1646, false, 66), (1652, false, 66), (1653, false, 66), (1654, false, 44), (1656, false, 66), (1657, false, 66), (1668, false, 66), (1669, false, 33), (1670, false, 66), (1672, false, 33), (1673, false, 33), (1676, false, 66), (1677, false, 33), (1678, false, 66), (1700, false, 33), (1702, false, 33), (1704, false, 33), (1708, false, 33), (1710, false, 33), (1716, false, 33), (1718, false, 11), (1720, false, 33), (1764, false, 66), (1765, false, 66), (1766, false, 44), (1768, false, 66), (1769, false, 66), (1772, false, 33), (1773, false, 33), (1774, false, 33), (1780, false, 66), (1781, false, 66), (1782, false, 44), (1784, false, 66), (1785, false, 66), (1796, false, 33), (1797, false, 33), (1798, false, 33), (1800, false, 33), (1801, false, 33), (1804, false, 33), (1805, false, 33), (1806, false, 33), (1828, false, 33), (1830, false, 11), (1832, false, 33), (1844, false, 33), (1846, false, 11), (1848, false, 33), (1892, false, 33), (1893, false, 33), (1894, false, 33), (1896, false, 33), (1897, false, 33), (1900, false, 33), (1902, false, 33), (1908, false, 33), (1909, false, 33), (1910, false, 11), (1912, false, 33), (1913, false, 33), (1924, false, 33), (1926, false, 33), (1932, false, 33), (1934, false, 33), (2020, false, 33), (2021, false, 33), (2022, false, 11), (2024, false, 33), (2025, false, 33), (2036, false, 33), (2037, false, 33), (2038, false, 11), (2040, false, 33)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R191J149t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t2_sparse4)
    (cert := [(7, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (61, true, 1), (77, false, 1), (78, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R191J149t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
