import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse1)
    (cert := [(0, true, 1098), (1, true, 1342), (2, true, 550), (3, true, 1892), (4, true, 352), (5, true, 1892), (6, true, 1342), (7, true, 1694), (8, true, 1342), (9, true, 1342), (10, true, 1892), (11, true, 1342), (12, true, 1342), (13, true, 198), (14, true, 671), (15, true, 671), (16, true, 198), (17, true, 198), (18, true, 198), (19, true, 198), (20, true, 198), (21, true, 198), (22, true, 198), (23, true, 198), (24, true, 244), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 22), (29, true, 176), (30, true, 671), (31, true, 671), (32, true, 671), (33, true, 869), (34, true, 1144), (36, true, 869), (37, true, 396), (38, true, 748), (39, true, 869), (40, true, 473), (41, true, 352), (45, true, 244), (46, true, 1342), (47, true, 671), (48, true, 352), (49, true, 352), (50, true, 352), (51, true, 286), (52, true, 66), (53, true, 244), (54, true, 244), (55, true, 352), (56, true, 352), (57, true, 66), (58, true, 286), (59, true, 352), (60, true, 244), (61, true, 244), (62, true, 244), (63, true, 244), (64, true, 366), (65, true, 1098), (66, true, 122), (67, true, 352), (68, true, 244), (69, true, 242), (70, true, 110), (71, true, 352), (72, true, 244), (73, true, 352), (74, true, 976), (75, true, 610), (76, true, 244), (77, true, 427), (78, true, 1892), (79, true, 1892), (80, true, 1892), (81, true, 1892), (82, true, 1892), (83, true, 1892), (84, true, 1892), (85, true, 1342), (86, true, 902), (87, true, 352), (88, true, 352), (89, true, 352), (90, true, 352), (91, true, 352), (92, true, 352), (93, true, 352), (94, true, 352), (95, true, 352), (96, true, 352), (97, true, 352), (98, true, 352), (99, true, 352), (100, true, 550), (101, true, 352), (102, true, 352), (103, true, 198), (108, false, 244), (112, true, 2013)])
    (bcert := [(1188, false, 352), (1190, false, 352), (1192, false, 352), (1196, false, 352), (1198, false, 352), (1204, false, 352), (1208, false, 352), (1316, false, 352), (1320, false, 352), (1332, false, 352), (1336, false, 352), (1444, false, 352), (1448, false, 352), (1460, false, 352), (1464, false, 352), (1572, false, 352), (1576, false, 352), (1588, false, 352), (1592, false, 352), (1636, false, 550), (1637, false, 550), (1638, false, 550), (1640, false, 550), (1641, false, 550), (1644, false, 550), (1645, false, 198), (1646, false, 550), (1652, false, 550), (1653, false, 550), (1654, false, 198), (1656, false, 550), (1657, false, 550), (1668, false, 550), (1670, false, 550), (1676, false, 550), (1678, false, 550), (1764, false, 550), (1765, false, 550), (1766, false, 198), (1768, false, 550), (1769, false, 550), (1772, false, 198), (1773, false, 198), (1774, false, 198), (1780, false, 550), (1781, false, 550), (1782, false, 198), (1784, false, 550), (1785, false, 550), (1892, false, 550), (1893, false, 550), (1894, false, 198), (1896, false, 550), (1897, false, 550), (1900, false, 198), (1901, false, 198), (1902, false, 198), (1908, false, 550), (1909, false, 550), (1910, false, 198), (1912, false, 550), (1913, false, 550), (2020, false, 550), (2021, false, 550), (2022, false, 198), (2024, false, 550), (2025, false, 550), (2028, false, 198), (2029, false, 198), (2030, false, 198), (2036, false, 550), (2037, false, 550), (2038, false, 198), (2040, false, 550), (2041, false, 550)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 2 ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse1)
    (cert := [(35, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (110, false, 1), (111, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R447J405t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
