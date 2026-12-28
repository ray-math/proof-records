import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse7)
    (cert := [(14, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (77, false, 1), (81, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse7)
    (cert := [(0, true, 122), (1, true, 70), (2, true, 56), (3, true, 136), (4, true, 31), (5, true, 56), (6, true, 136), (7, true, 39), (8, true, 70), (9, true, 136), (10, true, 70), (11, true, 70), (12, true, 598), (13, true, 136), (14, true, 598), (15, true, 604), (16, true, 136), (17, true, 35), (18, true, 35), (19, true, 14), (20, true, 35), (21, true, 66), (22, true, 66), (23, true, 66), (24, true, 528), (27, true, 66), (28, true, 66), (29, true, 14), (30, true, 70), (31, true, 70), (32, true, 664), (33, true, 35), (34, true, 35), (35, true, 10), (36, true, 95), (37, true, 35), (38, true, 35), (39, true, 35), (40, true, 70), (41, true, 14), (42, true, 6), (43, true, 14), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 42), (49, true, 42), (50, true, 528), (51, true, 66), (52, true, 56), (53, true, 10), (54, true, 35), (55, true, 27), (56, true, 8), (57, true, 6), (58, true, 99), (59, true, 66), (60, true, 66), (61, true, 14), (62, true, 21), (63, true, 80), (64, true, 136), (65, true, 136), (66, true, 136), (67, true, 70), (68, true, 132), (69, true, 66), (70, true, 66), (71, true, 66), (72, true, 66), (73, true, 66), (74, true, 66), (75, true, 66), (77, false, 594), (78, false, 6), (79, false, 66), (80, true, 804), (81, false, 528)])
    (bcert := [(1126, false, 132), (1132, false, 66), (1133, false, 66), (1134, false, 66), (1142, false, 132), (1158, false, 132), (1164, false, 66), (1165, false, 66), (1166, false, 66), (1190, false, 132), (1196, false, 66), (1198, false, 66), (1206, false, 66), (1254, false, 132), (1260, false, 66), (1261, false, 66), (1262, false, 66), (1270, false, 132), (1286, false, 132), (1292, false, 66), (1293, false, 66), (1294, false, 66), (1318, false, 66), (1334, false, 66), (1382, false, 132), (1388, false, 66), (1389, false, 66), (1390, false, 66), (1398, false, 132), (1414, false, 132), (1420, false, 66), (1421, false, 66), (1422, false, 66), (1446, false, 132), (1452, false, 66), (1454, false, 66), (1462, false, 66), (1510, false, 132), (1516, false, 66), (1517, false, 66), (1518, false, 66), (1526, false, 132), (1542, false, 132), (1548, false, 66), (1549, false, 66), (1550, false, 66), (1574, false, 66), (1590, false, 66), (1636, false, 66), (1637, false, 66), (1638, false, 66), (1640, false, 66), (1641, false, 66), (1652, false, 66), (1653, false, 66), (1654, false, 66), (1656, false, 66), (1657, false, 66), (1668, false, 66), (1669, false, 66), (1670, false, 66), (1672, false, 66), (1673, false, 66), (1700, false, 66), (1702, false, 66), (1764, false, 66), (1765, false, 66), (1766, false, 66), (1768, false, 66), (1769, false, 66), (1780, false, 66), (1781, false, 66), (1782, false, 66), (1784, false, 66), (1785, false, 66), (1796, false, 66), (1797, false, 66), (1798, false, 66), (1800, false, 66), (1801, false, 66), (1892, false, 66), (1893, false, 66), (1894, false, 66), (1896, false, 66), (1897, false, 66), (1908, false, 66), (1909, false, 66), (1910, false, 66), (1912, false, 66), (1913, false, 66), (1924, false, 66), (1925, false, 66), (1926, false, 66), (1928, false, 66), (1929, false, 66), (1956, false, 66), (1958, false, 66), (2020, false, 66), (2021, false, 66), (2022, false, 66), (2024, false, 66), (2025, false, 66), (2036, false, 66), (2037, false, 66), (2038, false, 66), (2040, false, 66), (2041, false, 66), (2052, false, 66), (2053, false, 66), (2054, false, 66), (2056, false, 66), (2057, false, 66)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
