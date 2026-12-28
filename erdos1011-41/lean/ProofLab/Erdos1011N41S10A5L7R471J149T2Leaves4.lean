import ProofLab.Erdos1011N41S10A5L7R471J149T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse4)
    (cert := [(0, true, 703), (1, true, 142), (2, true, 805), (3, true, 550), (4, true, 368), (5, true, 131), (6, true, 805), (7, true, 18), (8, true, 102), (9, true, 805), (10, true, 29), (11, true, 652), (12, true, 550), (13, true, 102), (14, true, 550), (15, true, 153), (16, true, 110), (17, true, 110), (18, true, 161), (19, true, 153), (20, true, 153), (21, true, 102), (22, true, 102), (23, true, 102), (24, true, 550), (25, true, 153), (26, true, 153), (27, true, 153), (28, true, 153), (29, true, 102), (30, true, 102), (31, true, 102), (32, true, 102), (33, true, 51), (34, true, 153), (35, true, 153), (36, true, 11), (37, true, 142), (38, true, 153), (39, true, 113), (40, true, 40), (41, true, 62), (42, true, 91), (43, true, 550), (44, true, 848), (45, true, 550), (46, true, 110), (47, true, 550), (48, true, 298), (52, true, 110), (53, true, 124), (54, true, 805), (55, true, 168), (56, true, 3), (57, true, 550), (58, true, 550), (59, true, 110), (60, true, 110), (61, true, 110), (62, true, 110), (63, true, 440), (64, true, 220), (65, true, 161), (66, true, 110), (67, true, 185), (68, true, 526), (69, true, 110), (70, true, 330), (71, true, 43), (72, true, 389), (73, true, 51), (74, true, 51), (75, true, 463), (76, true, 87), (77, true, 550), (78, true, 51), (79, true, 295), (80, true, 805), (81, true, 295), (82, true, 255), (83, true, 51), (84, true, 51), (85, true, 110), (86, true, 165), (87, true, 703), (88, true, 593), (89, true, 805), (90, true, 805), (91, true, 550), (92, true, 204), (93, true, 51), (94, true, 51), (95, true, 51), (96, true, 51), (97, true, 51), (98, true, 102), (99, true, 51), (100, true, 51), (101, true, 51), (102, true, 51), (103, true, 51), (104, true, 51), (105, true, 102), (106, true, 51), (107, true, 153), (108, true, 102), (110, false, 298), (111, false, 161), (112, true, 550), (113, true, 550), (114, true, 848)])
    (bcert := [(1132, false, 153), (1133, false, 153), (1134, false, 153), (1156, false, 102), (1157, false, 102), (1158, false, 102), (1160, false, 102), (1164, false, 51), (1165, false, 51), (1166, false, 51), (1196, false, 153), (1198, false, 153), (1260, false, 153), (1261, false, 51), (1262, false, 153), (1284, false, 102), (1286, false, 102), (1288, false, 102), (1292, false, 51), (1294, false, 51), (1388, false, 153), (1389, false, 153), (1390, false, 153), (1412, false, 102), (1413, false, 102), (1414, false, 102), (1416, false, 102), (1420, false, 51), (1421, false, 51), (1422, false, 51), (1452, false, 153), (1454, false, 153), (1516, false, 153), (1517, false, 51), (1518, false, 153), (1540, false, 102), (1542, false, 102), (1544, false, 102), (1548, false, 51), (1550, false, 51), (1636, false, 153), (1637, false, 153), (1638, false, 153), (1640, false, 153), (1641, false, 51), (1644, false, 102), (1645, false, 102), (1646, false, 102), (1652, false, 153), (1653, false, 51), (1654, false, 153), (1656, false, 153), (1657, false, 51), (1668, false, 51), (1669, false, 51), (1670, false, 51), (1672, false, 51), (1700, false, 153), (1702, false, 153), (1708, false, 102), (1710, false, 102), (1764, false, 153), (1765, false, 51), (1766, false, 153), (1768, false, 153), (1769, false, 51), (1772, false, 102), (1774, false, 102), (1780, false, 153), (1781, false, 51), (1782, false, 153), (1784, false, 153), (1785, false, 51), (1796, false, 51), (1798, false, 51), (1800, false, 51), (1892, false, 153), (1893, false, 153), (1894, false, 153), (1896, false, 153), (1897, false, 51), (1900, false, 102), (1901, false, 102), (1902, false, 102), (1908, false, 153), (1909, false, 51), (1910, false, 153), (1912, false, 153), (1913, false, 51), (1924, false, 51), (1925, false, 51), (1926, false, 51), (1928, false, 51), (1956, false, 153), (1958, false, 153), (1964, false, 102), (1966, false, 102), (2020, false, 153), (2021, false, 51), (2022, false, 153), (2024, false, 153), (2025, false, 51), (2028, false, 102), (2030, false, 102), (2036, false, 153), (2037, false, 51), (2038, false, 153), (2040, false, 153), (2052, false, 51), (2054, false, 51), (2056, false, 51)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R471J149t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse4)
    (cert := [(48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (110, false, 1), (111, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R471J149t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
