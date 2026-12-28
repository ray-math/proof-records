import ProofLab.Erdos1011N41S10A6L5StarR239J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse3)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 32), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 4), (13, true, 12), (14, true, 16), (33, true, 16), (34, true, 2), (35, true, 2), (36, true, 16), (37, true, 16), (38, true, 16), (39, true, 16), (40, true, 42), (41, true, 26), (43, true, 2), (44, true, 2), (46, true, 10), (47, true, 16), (48, true, 16), (49, true, 16), (51, true, 6), (53, true, 26), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 10), (62, true, 8), (63, true, 2), (64, true, 18), (67, true, 16), (69, true, 16), (70, true, 16), (73, true, 16), (76, true, 1), (77, true, 7), (78, true, 16), (79, true, 16), (82, true, 16), (88, true, 10), (89, false, 16), (91, true, 58), (92, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse3)
    (cert := [(0, true, 22), (1, true, 8), (3, true, 32), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (11, true, 13), (12, true, 16), (14, true, 13), (15, true, 3), (16, true, 6), (17, true, 6), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 2), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 3), (26, true, 3), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 4), (32, true, 2), (33, true, 16), (36, true, 16), (37, true, 16), (38, true, 16), (39, true, 16), (40, true, 16), (42, true, 16), (45, true, 14), (46, true, 38), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 6), (52, true, 2), (53, true, 22), (54, true, 2), (61, true, 16), (65, true, 3), (66, true, 13), (67, true, 16), (68, true, 6), (69, true, 20), (71, true, 6), (72, true, 6), (74, true, 6), (75, true, 4), (77, true, 8), (78, true, 22), (79, true, 22), (80, true, 22), (81, true, 22), (82, true, 22), (83, true, 16), (84, true, 6), (85, true, 6), (86, true, 6), (88, true, 52), (89, false, 16), (91, true, 32), (92, true, 16)])
    (bcert := [(1380, false, 6), (1381, false, 6), (1382, false, 6), (1384, false, 6), (1385, false, 6), (1388, false, 6), (1390, false, 6), (1412, false, 6), (1413, false, 6), (1414, false, 6), (1416, false, 6), (1417, false, 6), (1444, false, 6), (1445, false, 6), (1446, false, 6), (1448, false, 6), (1449, false, 6), (1476, false, 6), (1477, false, 6), (1478, false, 6), (1480, false, 6), (1481, false, 6), (1508, false, 6), (1509, false, 6), (1510, false, 6), (1512, false, 6), (1513, false, 6), (1516, false, 6), (1518, false, 6), (1540, false, 6), (1541, false, 6), (1542, false, 6), (1544, false, 6), (1545, false, 6), (1572, false, 6), (1573, false, 6), (1574, false, 6), (1576, false, 6), (1577, false, 6), (1604, false, 6), (1605, false, 6), (1606, false, 6), (1608, false, 6), (1609, false, 6), (1636, false, 6), (1637, false, 6), (1638, false, 6), (1640, false, 6), (1641, false, 6), (1644, false, 6), (1646, false, 6), (1668, false, 6), (1669, false, 6), (1670, false, 6), (1672, false, 6), (1673, false, 6), (1700, false, 6), (1701, false, 6), (1702, false, 6), (1704, false, 6), (1705, false, 6), (1732, false, 6), (1733, false, 6), (1734, false, 6), (1736, false, 6), (1737, false, 6), (1764, false, 6), (1765, false, 6), (1766, false, 6), (1768, false, 6), (1769, false, 6), (1772, false, 6), (1774, false, 6), (1796, false, 6), (1797, false, 6), (1798, false, 6), (1800, false, 6), (1801, false, 6), (1828, false, 6), (1829, false, 6), (1830, false, 6), (1832, false, 6), (1833, false, 6), (1860, false, 6), (1861, false, 6), (1862, false, 6), (1864, false, 6), (1865, false, 6), (1892, false, 6), (1893, false, 6), (1894, false, 6), (1896, false, 6), (1897, false, 6), (1900, false, 6), (1902, false, 6), (1924, false, 6), (1925, false, 6), (1926, false, 6), (1928, false, 6), (1929, false, 6), (1956, false, 6), (1957, false, 6), (1958, false, 6), (1960, false, 6), (1961, false, 6), (1988, false, 6), (1989, false, 6), (1990, false, 6), (1992, false, 6), (1993, false, 6), (2020, false, 6), (2021, false, 6), (2022, false, 6), (2024, false, 6), (2025, false, 6), (2028, false, 6), (2030, false, 6), (2052, false, 6), (2053, false, 6), (2054, false, 6), (2056, false, 6), (2057, false, 6), (2084, false, 6), (2085, false, 6), (2086, false, 6), (2088, false, 6), (2089, false, 6), (2116, false, 6), (2117, false, 6), (2118, false, 6), (2120, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
