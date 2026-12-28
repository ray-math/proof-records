import ProofLab.Erdos1011N41S10A6L7EdgeR501J149T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse8)
    (cert := [(0, true, 52), (1, true, 40), (2, true, 32), (3, true, 60), (4, true, 32), (5, true, 60), (6, true, 40), (7, true, 60), (8, true, 40), (9, true, 20), (10, true, 40), (11, true, 40), (12, true, 52), (13, true, 60), (14, true, 20), (15, true, 20), (16, true, 8), (17, true, 1), (18, true, 1), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (26, true, 1), (27, true, 1), (28, true, 20), (29, true, 20), (30, true, 8), (31, true, 40), (32, true, 40), (33, true, 60), (34, true, 8), (35, true, 12), (36, true, 20), (37, true, 48), (38, true, 12), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 40), (43, true, 8), (44, true, 12), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 32), (51, true, 16), (52, true, 40), (53, true, 20), (54, true, 20), (55, true, 20), (56, true, 20), (57, true, 20), (58, true, 40), (59, true, 20), (60, true, 10), (61, true, 10), (62, true, 8), (63, true, 12), (64, true, 28), (65, true, 60), (66, true, 60), (67, true, 60), (68, true, 40), (69, true, 39), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 20), (75, true, 20), (76, true, 20), (77, true, 20), (78, true, 20), (79, true, 19), (80, true, 20), (82, false, 20), (83, false, 12), (84, false, 20), (85, true, 140), (86, true, 40)])
    (bcert := [(1126, false, 39), (1132, false, 19), (1133, false, 19), (1134, false, 19), (1142, false, 39), (1158, false, 39), (1164, false, 19), (1165, false, 19), (1166, false, 19), (1190, false, 39), (1196, false, 19), (1198, false, 19), (1206, false, 19), (1254, false, 39), (1260, false, 19), (1261, false, 19), (1262, false, 19), (1270, false, 39), (1286, false, 39), (1292, false, 19), (1293, false, 19), (1294, false, 19), (1318, false, 19), (1334, false, 19), (1382, false, 39), (1388, false, 19), (1389, false, 19), (1390, false, 19), (1398, false, 39), (1414, false, 39), (1420, false, 19), (1421, false, 19), (1422, false, 19), (1446, false, 39), (1452, false, 19), (1454, false, 19), (1462, false, 19), (1510, false, 39), (1516, false, 19), (1517, false, 19), (1518, false, 19), (1526, false, 39), (1542, false, 39), (1548, false, 19), (1549, false, 19), (1550, false, 19), (1574, false, 19), (1590, false, 19), (1636, false, 20), (1637, false, 20), (1638, false, 20), (1640, false, 20), (1641, false, 20), (1652, false, 20), (1653, false, 20), (1654, false, 20), (1656, false, 20), (1657, false, 20), (1668, false, 20), (1669, false, 20), (1670, false, 20), (1672, false, 20), (1673, false, 20), (1700, false, 20), (1702, false, 20), (1764, false, 20), (1765, false, 20), (1766, false, 20), (1768, false, 20), (1769, false, 20), (1780, false, 20), (1781, false, 20), (1782, false, 20), (1784, false, 20), (1785, false, 20), (1796, false, 20), (1797, false, 20), (1798, false, 20), (1800, false, 20), (1801, false, 20), (1892, false, 20), (1893, false, 20), (1894, false, 20), (1896, false, 20), (1897, false, 20), (1908, false, 20), (1909, false, 20), (1910, false, 20), (1912, false, 20), (1913, false, 20), (1924, false, 20), (1925, false, 20), (1926, false, 20), (1928, false, 20), (1929, false, 20), (1956, false, 20), (1958, false, 20), (2020, false, 20), (2021, false, 20), (2022, false, 20), (2024, false, 20), (2025, false, 20), (2036, false, 20), (2037, false, 20), (2038, false, 20), (2040, false, 20), (2041, false, 20), (2052, false, 20), (2053, false, 20), (2054, false, 20), (2056, false, 20), (2057, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J149t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse8)
    (cert := [(11, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (82, false, 1), (84, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R501J149t2_sparse8_subset r hr


end ProofLab.Erdos1011N41
