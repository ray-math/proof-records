import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0_eq : erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 501 405 2) [0, 1, 3, 36, 64, 75, 85, 100, 110, 111, 121, 122, 123, 163, 164, 176, 495, 682, 697, 711, 712, 716, 717, 724] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1 : List Erdos1011Row := [⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1_eq : erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 501 405 2) [725, 726, 729, 733, 803, 823, 887, 898, 912, 920, 936, 1008, 1025, 1089, 1092, 1103, 1117, 1128, 1141, 1191, 1206, 1218, 1221, 1241] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2 : List Erdos1011Row := [⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(142, (2 : Int)), (174, (2 : Int)), (505, (2 : Int)), (646, (2 : Int)), (652, (2 : Int)), (654, (4 : Int)), (678, (2 : Int)), (684, (2 : Int)), (686, (4 : Int)), (761, (2 : Int)), (889, (2 : Int)), (1001, (2 : Int)), (1005, (2 : Int)), (1006, (2 : Int)), (1013, (2 : Int)), (1014, (2 : Int)), (1016, (2 : Int)), (1017, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(142, (2 : Int)), (174, (2 : Int)), (646, (2 : Int)), (652, (2 : Int)), (654, (4 : Int)), (678, (2 : Int)), (684, (2 : Int)), (686, (4 : Int)), (1017, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2_eq : erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 501 405 2) [1246, 1263, 1272, 1276, 1279, 1370, 1392, 1413, 1425, 1426, 1450, 1573, 1575, 1713, 1714, 1715, 1717, 1718, 1719, 1720, 1722] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3 : List Erdos1011Row := [⟨[(1126, (1 : Int)), (1132, (1 : Int)), (1133, (1 : Int)), (1134, (1 : Int)), (1142, (1 : Int)), (1158, (1 : Int)), (1164, (1 : Int)), (1165, (1 : Int)), (1166, (1 : Int)), (1190, (1 : Int)), (1196, (1 : Int)), (1198, (1 : Int)), (1206, (1 : Int)), (1254, (1 : Int)), (1260, (1 : Int)), (1261, (1 : Int)), (1262, (1 : Int)), (1270, (1 : Int)), (1286, (1 : Int)), (1292, (1 : Int)), (1293, (1 : Int)), (1294, (1 : Int)), (1318, (1 : Int)), (1324, (1 : Int)), (1326, (1 : Int)), (1334, (1 : Int)), (1382, (1 : Int)), (1388, (1 : Int)), (1389, (1 : Int)), (1390, (1 : Int)), (1398, (1 : Int)), (1414, (1 : Int)), (1420, (1 : Int)), (1421, (1 : Int)), (1422, (1 : Int)), (1446, (1 : Int)), (1452, (1 : Int)), (1454, (1 : Int)), (1462, (1 : Int)), (1510, (1 : Int)), (1516, (1 : Int)), (1517, (1 : Int)), (1518, (1 : Int)), (1526, (1 : Int)), (1542, (1 : Int)), (1548, (1 : Int)), (1549, (1 : Int)), (1550, (1 : Int)), (1574, (1 : Int)), (1580, (1 : Int)), (1582, (1 : Int)), (1590, (1 : Int)), (1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1653, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1657, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1700, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1708, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1781, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1785, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1828, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1836, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1909, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1913, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1956, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1964, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2037, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2041, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2057, (1 : Int)), (2060, (1 : Int)), (2061, (1 : Int)), (2062, (1 : Int)), (2084, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2092, (1 : Int)), (2094, (1 : Int)), (2100, (1 : Int)), (2102, (1 : Int)), (2104, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2062, (1 : Int)), (1038, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2094, (1 : Int)), (1070, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2102, (1 : Int)), (1078, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1126, (-1 : Int)), (1134, (-1 : Int)), (1142, (-1 : Int)), (1158, (-1 : Int)), (1166, (-1 : Int)), (1190, (-1 : Int)), (1198, (-1 : Int)), (1206, (-1 : Int)), (1254, (-1 : Int)), (1262, (-1 : Int)), (1270, (-1 : Int)), (1286, (-1 : Int)), (1294, (-1 : Int)), (1318, (-1 : Int)), (1326, (-1 : Int)), (1334, (-1 : Int)), (1382, (-1 : Int)), (1390, (-1 : Int)), (1398, (-1 : Int)), (1414, (-1 : Int)), (1422, (-1 : Int)), (1446, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1510, (-1 : Int)), (1518, (-1 : Int)), (1526, (-1 : Int)), (1542, (-1 : Int)), (1550, (-1 : Int)), (1574, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1638, (-1 : Int)), (1646, (-1 : Int)), (1654, (-1 : Int)), (1670, (-1 : Int)), (1678, (-1 : Int)), (1702, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1766, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1806, (-1 : Int)), (1830, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1894, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1926, (-1 : Int)), (1934, (-1 : Int)), (1958, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (2022, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2054, (-1 : Int)), (2062, (-1 : Int)), (2086, (-1 : Int)), (2094, (-1 : Int)), (2102, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1132, (-1 : Int)), (1133, (-1 : Int)), (1134, (-1 : Int)), (1164, (-1 : Int)), (1165, (-1 : Int)), (1166, (-1 : Int)), (1196, (-1 : Int)), (1198, (-1 : Int)), (1260, (-1 : Int)), (1261, (-1 : Int)), (1262, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1388, (-1 : Int)), (1389, (-1 : Int)), (1390, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1516, (-1 : Int)), (1517, (-1 : Int)), (1518, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1644, (-1 : Int)), (1645, (-1 : Int)), (1646, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1708, (-1 : Int)), (1710, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1636, (-1 : Int)), (1637, (-1 : Int)), (1638, (-1 : Int)), (1640, (-1 : Int)), (1641, (-1 : Int)), (1644, (-1 : Int)), (1645, (-1 : Int)), (1646, (-1 : Int)), (1652, (-1 : Int)), (1653, (-1 : Int)), (1654, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1668, (-1 : Int)), (1669, (-1 : Int)), (1670, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1700, (-1 : Int)), (1702, (-1 : Int)), (1704, (-1 : Int)), (1708, (-1 : Int)), (1710, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1764, (-1 : Int)), (1765, (-1 : Int)), (1766, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1892, (-1 : Int)), (1893, (-1 : Int)), (1894, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1908, (-1 : Int)), (1909, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2041, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3_eq : erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3 = erdos1011LPSelectRows (coverPreRows 10 7 501 2 (erdos1011CapUniverse 10 7 6) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 6 501)) [0, 92, 102, 104, 106, 107, 109, 121, 131, 133, 135, 136, 138, 150, 160, 162, 164, 165, 167, 169, 170, 171] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part4 : List Erdos1011Row := [⟨[(1206, (-1 : Int)), (1318, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1334, (-1 : Int)), (1446, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1574, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1704, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part4, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part4,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part5 : List Erdos1011Row := [⟨[(1165, (-1 : Int)), (1286, (-1 : Int)), (1292, (-1 : Int)), (1293, (-1 : Int)), (1294, (-1 : Int)), (1414, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1542, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2057, (-1 : Int)), (2060, (-1 : Int)), (2061, (-1 : Int)), (2062, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part5, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part5,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part6 : List Erdos1011Row := [⟨[(1270, (-1 : Int)), (1318, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1334, (-1 : Int)), (1398, (-1 : Int)), (1446, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1526, (-1 : Int)), (1574, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1653, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1704, (-1 : Int)), (1720, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1908, (-1 : Int)), (1909, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2041, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2094, (-1 : Int)), (2100, (-1 : Int)), (2102, (-1 : Int)), (2104, (-1 : Int)), (2, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part6, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part6,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 1, 2, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part4 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part5 ++ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0, r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part4 ++ (erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part5 ++ erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part5_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_part6_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R501J405t2_sparse0_subset
end ProofLab.Erdos1011N41
