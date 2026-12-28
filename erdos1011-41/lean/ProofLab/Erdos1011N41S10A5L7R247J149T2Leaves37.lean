import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse37

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse37)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 2), (17, true, 1), (18, true, 1), (21, true, 21), (22, true, 20), (23, true, 1), (24, true, 21), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 2), (30, true, 2), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 1), (35, true, 1), (36, true, 2), (37, true, 2), (38, true, 3), (39, true, 2), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (55, false, 20), (58, false, 1), (59, true, 4), (60, true, 4), (61, true, 22), (63, true, 4), (64, true, 21)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1385, false, 1), (1388, false, 1), (1389, false, 1), (1390, false, 1), (1396, false, 1), (1397, false, 1), (1400, false, 1), (1401, false, 1), (1412, false, 1), (1414, false, 1), (1420, false, 1), (1422, false, 1), (1444, false, 1), (1446, false, 1), (1452, false, 1), (1454, false, 1), (1508, false, 1), (1509, false, 1), (1512, false, 1), (1513, false, 1), (1516, false, 1), (1517, false, 1), (1524, false, 1), (1525, false, 1), (1528, false, 1), (1529, false, 1), (1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1645, false, 1), (1646, false, 1), (1652, false, 1), (1653, false, 1), (1656, false, 1), (1657, false, 1), (1668, false, 1), (1670, false, 1), (1676, false, 1), (1678, false, 1), (1700, false, 1), (1702, false, 1), (1708, false, 1), (1710, false, 1), (1764, false, 1), (1765, false, 1), (1768, false, 1), (1769, false, 1), (1772, false, 1), (1773, false, 1), (1780, false, 1), (1781, false, 1), (1784, false, 1), (1785, false, 1), (1892, false, 1), (1893, false, 1), (1894, false, 1), (1896, false, 1), (1897, false, 1), (1900, false, 1), (1901, false, 1), (1902, false, 1), (1908, false, 1), (1909, false, 1), (1912, false, 1), (1913, false, 1), (1924, false, 1), (1926, false, 1), (1932, false, 1), (1934, false, 1), (1956, false, 1), (1958, false, 1), (1964, false, 1), (1966, false, 1), (2020, false, 1), (2021, false, 1), (2024, false, 1), (2025, false, 1), (2028, false, 1), (2029, false, 1), (2036, false, 1), (2037, false, 1), (2040, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse37_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse37)
    (cert := [(13, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (19, true, 1), (20, true, 1), (38, true, 1), (58, false, 1), (59, true, 3), (62, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse37_subset r hr


end ProofLab.Erdos1011N41
