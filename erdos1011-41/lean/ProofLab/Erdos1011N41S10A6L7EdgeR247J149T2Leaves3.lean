import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse3)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 36), (4, true, 36), (6, true, 36), (8, true, 36), (9, true, 36), (10, true, 54), (11, true, 36), (12, true, 36), (18, true, 20), (19, true, 70), (20, true, 70), (21, true, 20), (22, true, 90), (23, true, 36), (24, true, 36), (25, true, 18), (26, true, 522), (27, true, 20), (28, true, 70), (29, true, 70), (30, true, 20), (31, true, 36), (32, true, 306), (33, true, 36), (34, true, 54), (36, true, 90), (37, true, 90), (38, true, 30), (39, true, 150), (40, true, 90), (41, true, 40), (42, true, 50), (43, true, 70), (44, true, 10), (45, true, 100), (46, true, 34), (47, true, 70), (54, true, 54), (55, true, 324), (57, true, 180), (58, true, 90), (59, true, 90), (60, true, 36), (61, true, 18), (62, true, 36), (63, true, 90), (64, true, 36), (65, true, 18), (66, true, 36), (67, true, 180), (68, true, 45), (71, true, 36), (72, true, 36), (73, true, 36), (77, false, 522), (80, true, 342), (82, false, 414)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(910, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse3)
    (cert := [(0, true, 2), (3, true, 2), (5, true, 1), (7, true, 1), (8, true, 1), (12, true, 4), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (35, true, 4), (47, true, 1), (48, true, 2), (49, true, 6), (50, true, 2), (51, true, 2), (52, true, 1), (53, true, 1), (56, true, 1), (69, true, 1), (70, true, 2), (71, true, 2), (72, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (78, true, 15), (80, true, 2), (81, true, 1), (82, true, 1), (83, false, 4)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1), (1262, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1385, false, 1), (1388, false, 1), (1389, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1412, false, 1), (1414, false, 1), (1420, false, 1), (1422, false, 1), (1444, false, 1), (1446, false, 1), (1452, false, 1), (1454, false, 1), (1460, false, 1), (1462, false, 1), (1508, false, 1), (1509, false, 1), (1510, false, 1), (1512, false, 1), (1513, false, 1), (1516, false, 1), (1517, false, 1), (1518, false, 1), (1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1645, false, 1), (1646, false, 1), (1652, false, 1), (1654, false, 1), (1668, false, 1), (1670, false, 1), (1676, false, 1), (1678, false, 1), (1700, false, 1), (1702, false, 1), (1708, false, 1), (1710, false, 1), (1716, false, 1), (1718, false, 1), (1764, false, 1), (1765, false, 1), (1766, false, 1), (1768, false, 1), (1769, false, 1), (1772, false, 1), (1773, false, 1), (1774, false, 1), (1892, false, 1), (1893, false, 1), (1894, false, 1), (1896, false, 1), (1897, false, 1), (1900, false, 1), (1901, false, 1), (1902, false, 1), (1908, false, 1), (1910, false, 1), (1924, false, 1), (1926, false, 1), (1932, false, 1), (1934, false, 1), (1956, false, 1), (1958, false, 1), (1964, false, 1), (1966, false, 1), (1972, false, 1), (1974, false, 1), (2020, false, 1), (2021, false, 1), (2022, false, 1), (2024, false, 1), (2025, false, 1), (2028, false, 1), (2029, false, 1), (2030, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
