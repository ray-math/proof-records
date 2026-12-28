import ProofLab.Erdos1011N41S10A5L7R191J149T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t2_sparse7)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 12), (12, true, 2), (14, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 10), (30, true, 4), (31, true, 12), (32, true, 10), (37, true, 2), (38, true, 2), (39, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (47, true, 2), (50, true, 2), (52, true, 2), (55, true, 2), (56, true, 2), (58, true, 4), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (68, true, 2), (71, true, 2), (72, true, 2), (74, true, 1), (77, true, 2), (79, true, 12), (80, true, 2), (85, true, 30), (86, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R191J149t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J149t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J149t2_sparse7)
    (cert := [(0, true, 110), (1, true, 22), (2, true, 22), (4, true, 22), (5, true, 110), (7, true, 44), (8, true, 110), (9, true, 66), (10, true, 66), (11, true, 66), (13, true, 66), (15, true, 44), (16, true, 22), (17, true, 22), (18, true, 44), (19, true, 44), (20, true, 44), (21, true, 66), (22, true, 66), (24, true, 30), (26, true, 110), (27, true, 66), (28, true, 44), (33, true, 66), (34, true, 66), (35, true, 110), (36, true, 66), (37, true, 30), (38, true, 66), (40, true, 66), (41, true, 24), (42, true, 6), (44, true, 30), (45, true, 44), (46, true, 22), (48, true, 66), (49, true, 6), (50, true, 24), (51, true, 66), (53, true, 44), (54, true, 44), (56, true, 44), (57, true, 110), (59, true, 22), (60, true, 66), (61, true, 30), (63, true, 30), (64, true, 18), (66, true, 12), (67, true, 6), (69, true, 24), (70, true, 30), (73, true, 30), (74, true, 15), (75, true, 18), (76, true, 66), (77, true, 110), (78, true, 110), (79, true, 110), (80, true, 66), (81, true, 44), (82, true, 44), (83, true, 44), (85, true, 220), (86, true, 308)])
    (bcert := [(1380, false, 44), (1381, false, 44), (1382, false, 44), (1384, false, 44), (1385, false, 44), (1388, false, 44), (1389, false, 44), (1390, false, 44), (1396, false, 44), (1397, false, 44), (1398, false, 44), (1400, false, 44), (1401, false, 44), (1412, false, 44), (1414, false, 44), (1420, false, 44), (1422, false, 44), (1508, false, 44), (1509, false, 44), (1510, false, 44), (1512, false, 44), (1513, false, 44), (1516, false, 44), (1517, false, 44), (1518, false, 44), (1524, false, 44), (1525, false, 44), (1526, false, 44), (1528, false, 44), (1529, false, 44), (1636, false, 44), (1637, false, 44), (1638, false, 44), (1640, false, 44), (1641, false, 44), (1644, false, 44), (1645, false, 44), (1646, false, 44), (1652, false, 44), (1653, false, 44), (1654, false, 44), (1656, false, 44), (1657, false, 44), (1668, false, 44), (1670, false, 44), (1676, false, 44), (1678, false, 44), (1764, false, 44), (1765, false, 44), (1766, false, 44), (1768, false, 44), (1769, false, 44), (1772, false, 44), (1773, false, 44), (1774, false, 44), (1780, false, 44), (1781, false, 44), (1782, false, 44), (1784, false, 44), (1785, false, 44), (1892, false, 44), (1893, false, 44), (1894, false, 44), (1896, false, 44), (1897, false, 44), (1900, false, 44), (1901, false, 44), (1902, false, 44), (1908, false, 44), (1909, false, 44), (1910, false, 44), (1912, false, 44), (1913, false, 44), (1924, false, 44), (1926, false, 44), (1932, false, 44), (1934, false, 44), (2020, false, 44), (2021, false, 44), (2022, false, 44), (2024, false, 44), (2025, false, 44), (2028, false, 44), (2029, false, 44), (2030, false, 44), (2036, false, 44), (2037, false, 44), (2038, false, 44), (2040, false, 44)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R191J149t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
