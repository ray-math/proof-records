import ProofLab.Erdos1011N41S10A5L7R471J149T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 2 ++ [⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t2_sparse7)
    (cert := [(0, true, 99), (1, true, 9), (2, true, 9), (3, true, 27), (4, true, 63), (5, true, 18), (6, true, 54), (7, true, 18), (8, true, 99), (9, true, 63), (10, true, 81), (11, true, 6), (12, true, 156), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 9), (18, true, 9), (19, true, 18), (20, true, 32), (21, true, 26), (22, true, 104), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 81), (37, true, 162), (38, true, 81), (39, true, 81), (40, true, 162), (41, true, 188), (42, true, 110), (43, true, 26), (44, true, 81), (45, true, 81), (46, true, 81), (47, true, 81), (48, true, 81), (49, true, 81), (50, true, 81), (51, true, 81), (52, true, 162), (53, true, 84), (54, true, 26), (55, true, 52), (56, true, 188), (57, true, 136), (58, true, 89), (59, true, 72), (60, true, 179), (61, true, 81), (62, true, 81), (63, true, 90), (64, true, 99), (65, true, 81), (66, true, 81), (67, true, 18), (68, true, 18), (69, true, 18), (70, true, 162), (71, true, 81)])
    (bcert := [(1132, false, 18), (1133, false, 18), (1134, false, 18), (1196, false, 18), (1198, false, 18), (1260, false, 18), (1261, false, 18), (1262, false, 18), (1388, false, 18), (1389, false, 18), (1390, false, 18), (1452, false, 18), (1454, false, 18), (1516, false, 18), (1517, false, 18), (1518, false, 18), (1636, false, 18), (1637, false, 18), (1638, false, 18), (1640, false, 18), (1641, false, 18), (1644, false, 18), (1645, false, 18), (1646, false, 18), (1652, false, 18), (1654, false, 18), (1700, false, 18), (1702, false, 18), (1708, false, 18), (1710, false, 18), (1716, false, 18), (1718, false, 18), (1764, false, 18), (1765, false, 18), (1766, false, 18), (1768, false, 18), (1769, false, 18), (1772, false, 18), (1773, false, 18), (1774, false, 18), (1892, false, 18), (1893, false, 18), (1894, false, 18), (1896, false, 18), (1897, false, 18), (1900, false, 18), (1901, false, 18), (1902, false, 18), (1908, false, 18), (1910, false, 18), (1956, false, 18), (1958, false, 18), (1964, false, 18), (1966, false, 18), (1972, false, 18), (1974, false, 18), (2020, false, 18), (2021, false, 18), (2022, false, 18), (2024, false, 18), (2025, false, 18), (2028, false, 18), (2029, false, 18), (2030, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R471J149t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
