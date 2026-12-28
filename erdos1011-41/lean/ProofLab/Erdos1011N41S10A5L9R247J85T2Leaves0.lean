import ProofLab.Erdos1011N41S10A5L9R247J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R247J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 247 85 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 247 85 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R247J85t2_sparse0)
    (cert := [(0, true, 10157), (1, true, 4062), (2, true, 8661), (3, true, 2031), (4, true, 10157), (5, true, 3520), (6, true, 6093), (7, true, 3518), (8, true, 9622), (9, true, 4060), (10, true, 8661), (11, true, 4597), (12, true, 1614), (13, true, 535), (14, true, 544), (15, true, 4062), (16, true, 2), (17, true, 1496), (18, true, 954), (19, true, 542), (20, true, 1496), (21, true, 5676), (22, true, 540), (23, true, 118), (24, true, 5558), (25, true, 542), (26, true, 2), (27, true, 5676), (28, true, 544), (29, true, 3161), (30, true, 2515), (31, true, 532), (32, true, 544), (33, true, 544), (34, true, 544), (35, true, 544), (36, true, 2974), (37, true, 2974), (38, true, 272), (39, true, 1079), (40, true, 4597), (41, true, 2028), (42, true, 958), (43, true, 1070), (44, true, 5676), (45, true, 1371), (46, true, 8661), (47, true, 1320), (48, true, 544), (49, true, 1730), (50, true, 3946), (51, true, 2568), (52, true, 9504), (53, true, 1848), (54, true, 4597), (55, true, 1079), (56, true, 544), (57, true, 544), (58, true, 1496), (59, true, 544), (60, true, 3518), (61, true, 2702), (62, true, 272), (63, true, 2566), (64, true, 10157), (65, true, 9078), (66, true, 9622), (67, true, 4062), (68, true, 7591), (69, true, 540), (70, true, 532), (71, true, 2028), (72, true, 2028), (73, true, 2568), (74, true, 1496), (75, true, 2031), (76, true, 3532), (77, true, 2028), (78, true, 535), (79, true, 4064), (80, true, 1496)])
    (bcert := [(1132, false, 5560), (1133, false, 5560), (1134, false, 5560), (1164, false, 5560), (1165, false, 1496), (1166, false, 5560), (1196, false, 5560), (1197, false, 5025), (1198, false, 4064), (1260, false, 5560), (1262, false, 5560), (1292, false, 5560), (1294, false, 5560), (1380, false, 4059), (1382, false, 4059), (1384, false, 4059), (1388, false, 2028), (1390, false, 2028), (1396, false, 4059), (1398, false, 2028), (1400, false, 4059), (1412, false, 4059), (1414, false, 4059), (1420, false, 2028), (1422, false, 2028), (1444, false, 4059), (1446, false, 2563), (1448, false, 4059), (1452, false, 2028), (1454, false, 532), (1460, false, 4059), (1462, false, 2028), (1464, false, 4059), (1636, false, 5563), (1637, false, 5563), (1638, false, 5563), (1640, false, 5563), (1641, false, 5563), (1644, false, 3532), (1645, false, 3532), (1646, false, 3532), (1652, false, 5563), (1653, false, 5563), (1654, false, 4067), (1656, false, 5563), (1657, false, 5563), (1668, false, 5563), (1669, false, 1499), (1670, false, 5563), (1672, false, 1499), (1673, false, 1499), (1676, false, 3532), (1678, false, 3532), (1700, false, 5563), (1701, false, 5028), (1702, false, 4067), (1704, false, 5028), (1705, false, 5028), (1708, false, 3532), (1709, false, 2997), (1710, false, 2036), (1716, false, 5028), (1717, false, 5028), (1718, false, 3532), (1720, false, 5028), (1721, false, 5028), (1764, false, 5563), (1765, false, 3), (1766, false, 5563), (1768, false, 3), (1769, false, 3), (1772, false, 3532), (1774, false, 3532), (1780, false, 3), (1781, false, 3), (1782, false, 3), (1784, false, 3), (1785, false, 3), (1796, false, 5563), (1797, false, 3), (1798, false, 5563), (1800, false, 3), (1801, false, 3), (1804, false, 3532), (1806, false, 3532), (1892, false, 2031), (1894, false, 2031), (1896, false, 1496), (1908, false, 1496), (1912, false, 1496), (1924, false, 2031), (1926, false, 2031), (1956, false, 2031), (1958, false, 535), (1960, false, 1496), (1972, false, 1496), (1976, false, 1496)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R247J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
