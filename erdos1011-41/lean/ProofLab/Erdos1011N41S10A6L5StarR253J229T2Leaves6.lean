import ProofLab.Erdos1011N41S10A6L5StarR253J229T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t2_sparse6)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 4), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 9), (9, true, 10), (10, true, 1), (11, true, 10), (13, true, 10), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 6), (21, true, 5), (22, true, 2), (23, true, 2), (24, true, 6), (26, true, 10), (27, true, 10), (29, true, 55), (31, true, 10), (33, true, 65), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 11), (42, true, 10), (43, true, 2), (44, true, 2), (45, true, 12), (46, true, 6), (47, true, 2), (48, true, 10), (50, true, 10), (52, true, 10), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 11), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (65, true, 11), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 11), (71, true, 1), (72, true, 11), (74, true, 6), (75, true, 5), (76, true, 2), (77, true, 9), (78, true, 1), (79, true, 4), (80, true, 65), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 6), (86, true, 10), (87, true, 9), (88, true, 10), (92, true, 75), (93, true, 10), (94, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J229t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(632, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J229t2_sparse6)
    (cert := [(0, true, 3), (1, true, 2), (2, true, 3), (3, true, 2), (4, true, 3), (5, true, 2), (6, true, 2), (7, true, 2), (12, true, 2), (13, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 3), (30, true, 2), (31, true, 2), (32, true, 4), (33, true, 2), (41, true, 2), (42, true, 2), (45, true, 3), (46, true, 1), (49, true, 2), (50, true, 1), (51, true, 3), (59, true, 2), (64, true, 2), (70, true, 2), (73, true, 2), (74, true, 2), (77, true, 2), (79, true, 1), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 3), (84, true, 3), (85, true, 1), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 8), (93, true, 5), (94, true, 2)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1190, false, 1), (1222, false, 1), (1254, false, 1), (1286, false, 1), (1318, false, 1), (1350, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1388, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1400, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1), (1508, false, 1), (1509, false, 1), (1510, false, 1), (1540, false, 1), (1541, false, 1), (1542, false, 1), (1572, false, 1), (1573, false, 1), (1574, false, 1), (1604, false, 1), (1605, false, 1), (1606, false, 1), (1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1644, false, 1), (1646, false, 1), (1652, false, 1), (1654, false, 1), (1656, false, 1), (1668, false, 1), (1669, false, 1), (1670, false, 1), (1700, false, 1), (1701, false, 1), (1702, false, 1), (1732, false, 1), (1733, false, 1), (1734, false, 1), (1764, false, 1), (1765, false, 1), (1766, false, 1), (1796, false, 1), (1797, false, 1), (1798, false, 1), (1828, false, 1), (1829, false, 1), (1830, false, 1), (1860, false, 1), (1861, false, 1), (1862, false, 1), (1892, false, 1), (1893, false, 1), (1894, false, 1), (1896, false, 1), (1900, false, 1), (1902, false, 1), (1908, false, 1), (1910, false, 1), (1912, false, 1), (1924, false, 1), (1925, false, 1), (1926, false, 1), (1956, false, 1), (1957, false, 1), (1958, false, 1), (1988, false, 1), (1989, false, 1), (1990, false, 1), (2020, false, 1), (2021, false, 1), (2022, false, 1), (2052, false, 1), (2053, false, 1), (2054, false, 1), (2084, false, 1), (2085, false, 1), (2086, false, 1), (2116, false, 1), (2117, false, 1), (2118, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse6_subset r hr


end ProofLab.Erdos1011N41
