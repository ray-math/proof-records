import ProofLab.Erdos1011N41S10A5L9R223J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R223J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R223J85t2_sparse0)
    (cert := [(0, true, 4036), (1, true, 572), (2, true, 484), (3, true, 4036), (4, true, 1624), (5, true, 4036), (6, true, 1712), (7, true, 3772), (8, true, 1712), (9, true, 3992), (10, true, 1540), (11, true, 2372), (12, true, 1756), (13, true, 938), (14, true, 44), (15, true, 44), (16, true, 172), (17, true, 1184), (18, true, 656), (19, true, 1668), (20, true, 172), (21, true, 220), (22, true, 1924), (23, true, 726), (24, true, 440), (25, true, 2650), (26, true, 172), (27, true, 172), (28, true, 1848), (29, true, 802), (30, true, 172), (31, true, 2650), (32, true, 172), (33, true, 172), (34, true, 172), (35, true, 1712), (36, true, 86), (37, true, 1024), (38, true, 498), (39, true, 2152), (40, true, 440), (41, true, 440), (42, true, 440), (43, true, 440), (44, true, 2650), (45, true, 262), (46, true, 2388), (47, true, 44), (48, true, 172), (49, true, 3552), (50, true, 540), (51, true, 1208), (52, true, 832), (53, true, 1982), (54, true, 3318), (55, true, 1570), (56, true, 1080), (57, true, 172), (58, true, 172), (59, true, 44), (60, true, 1626), (61, true, 1196), (62, true, 86), (63, true, 1239), (64, true, 4036), (65, true, 3820), (66, true, 3992), (67, true, 1712), (68, true, 2104), (69, true, 220), (70, true, 440), (71, true, 440), (72, true, 440), (73, true, 440), (74, true, 440), (75, true, 44), (76, true, 660), (77, true, 44), (78, true, 440), (79, true, 1444), (80, true, 220), (81, true, 396), (82, true, 1620), (83, true, 44), (84, true, 44), (85, true, 220)])
    (bcert := [(1156, false, 1664), (1157, false, 1664), (1158, false, 1664), (1160, false, 1664), (1161, false, 1664), (1164, false, 1664), (1165, false, 1400), (1166, false, 1664), (1284, false, 1664), (1286, false, 1664), (1292, false, 1664), (1294, false, 1664), (1380, false, 660), (1382, false, 660), (1384, false, 660), (1388, false, 660), (1390, false, 660), (1396, false, 660), (1398, false, 176), (1400, false, 660), (1412, false, 220), (1414, false, 220), (1420, false, 220), (1422, false, 220), (1444, false, 660), (1446, false, 220), (1448, false, 660), (1452, false, 220), (1454, false, 220), (1460, false, 660), (1462, false, 176), (1464, false, 660), (1636, false, 1884), (1637, false, 1884), (1638, false, 1884), (1640, false, 1884), (1641, false, 1884), (1644, false, 1884), (1645, false, 1840), (1646, false, 1884), (1652, false, 1884), (1653, false, 1884), (1654, false, 1840), (1656, false, 1884), (1657, false, 1884), (1668, false, 1444), (1669, false, 1224), (1670, false, 1444), (1672, false, 1224), (1673, false, 1224), (1676, false, 1444), (1677, false, 1180), (1678, false, 1444), (1700, false, 1884), (1701, false, 1840), (1702, false, 1840), (1704, false, 1840), (1705, false, 1840), (1708, false, 1840), (1709, false, 1796), (1710, false, 1840), (1716, false, 1840), (1717, false, 1840), (1718, false, 1796), (1720, false, 1840), (1721, false, 1840), (1764, false, 1884), (1766, false, 1884), (1772, false, 1884), (1774, false, 1884), (1796, false, 1444), (1798, false, 1444), (1804, false, 1444), (1806, false, 1444), (1892, false, 440), (1894, false, 440), (1900, false, 440), (1902, false, 440), (1956, false, 44)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R223J85t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
