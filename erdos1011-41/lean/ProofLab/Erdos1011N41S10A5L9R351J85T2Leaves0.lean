import ProofLab.Erdos1011N41S10A5L9R351J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R351J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R351J85t2_sparse0)
    (cert := [(0, true, 20), (1, true, 5), (3, true, 15), (5, true, 1), (8, true, 15), (9, true, 15), (14, true, 25), (15, true, 15), (16, true, 10), (18, true, 10), (19, true, 24), (20, true, 15), (21, true, 9), (22, true, 5), (23, true, 25), (24, true, 15), (25, true, 9), (26, true, 5), (27, true, 25), (28, true, 10), (33, true, 5), (34, true, 5), (35, true, 315), (37, true, 24), (39, true, 5), (40, true, 25), (41, true, 24), (43, true, 20), (44, true, 10), (45, true, 24), (47, true, 24), (49, true, 9), (50, true, 15), (51, true, 54), (54, true, 20), (56, true, 10), (57, true, 24), (60, true, 15), (61, true, 15), (63, true, 24), (64, true, 12), (65, true, 6), (66, true, 6), (68, true, 54), (71, true, 24), (72, true, 20), (73, true, 20), (74, true, 6), (75, true, 15), (76, true, 3), (78, true, 54), (82, true, 25), (83, true, 5), (85, true, 15), (86, true, 15), (87, true, 9), (88, true, 6), (90, true, 25), (91, true, 15), (92, true, 15), (93, true, 15), (94, true, 10), (96, true, 10), (98, true, 10), (100, false, 315)])
    (bcert := [(774, false, 20), (780, false, 60), (1156, false, 10), (1157, false, 10), (1158, false, 10), (1160, false, 10), (1161, false, 10), (1164, false, 10), (1165, false, 10), (1166, false, 10), (1412, false, 10), (1414, false, 10), (1420, false, 10), (1422, false, 10), (1636, false, 10), (1637, false, 10), (1638, false, 10), (1640, false, 10), (1641, false, 10), (1644, false, 10), (1645, false, 10), (1646, false, 10), (1652, false, 10), (1653, false, 10), (1654, false, 10), (1656, false, 10), (1657, false, 10), (1668, false, 10), (1669, false, 10), (1670, false, 10), (1672, false, 10), (1673, false, 10), (1676, false, 10), (1677, false, 10), (1678, false, 10), (1700, false, 10), (1702, false, 10), (1708, false, 10), (1710, false, 10), (1892, false, 10), (1894, false, 10), (1900, false, 10), (1902, false, 10), (1924, false, 10), (1926, false, 10), (1932, false, 10), (1934, false, 10), (1956, false, 10), (1958, false, 10), (1964, false, 10), (1966, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R351J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R351J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 351 85 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R351J85t2_sparse0)
    (cert := [(0, true, 1980), (2, true, 1980), (4, true, 495), (5, true, 913), (6, true, 635), (7, true, 1980), (9, true, 560), (10, true, 1775), (11, true, 10), (12, true, 635), (13, true, 1980), (14, true, 1905), (15, true, 625), (16, true, 635), (17, true, 635), (18, true, 205), (19, true, 2), (20, true, 2), (22, true, 1260), (25, true, 2), (27, true, 1260), (28, true, 140), (29, true, 140), (30, true, 75), (31, true, 75), (32, true, 75), (34, true, 280), (36, true, 635), (38, true, 2), (40, true, 1260), (42, true, 2), (44, true, 1260), (46, true, 2), (48, true, 2), (49, true, 2), (52, true, 631), (53, true, 631), (54, true, 720), (55, true, 360), (56, true, 180), (58, true, 2), (59, true, 720), (60, true, 540), (62, true, 2), (64, true, 2), (67, true, 631), (69, true, 631), (70, true, 2), (72, true, 1980), (73, true, 540), (74, true, 2), (77, true, 633), (79, true, 629), (80, true, 720), (81, true, 1800), (83, true, 1080), (84, true, 180), (85, true, 625), (86, true, 635), (88, true, 2), (89, true, 628), (90, true, 915), (91, true, 710), (92, true, 710), (93, true, 635), (94, true, 2410), (95, true, 1065), (96, true, 1345), (97, true, 75), (98, true, 205), (99, true, 1065), (100, true, 635)])
    (bcert := [(1156, false, 1345), (1157, false, 1345), (1158, false, 1345), (1160, false, 1345), (1161, false, 1345), (1164, false, 1345), (1165, false, 1345), (1166, false, 1345), (1252, false, 1065), (1253, false, 1065), (1254, false, 1065), (1256, false, 1065), (1257, false, 1065), (1260, false, 1065), (1261, false, 1065), (1262, false, 1065), (1268, false, 1065), (1270, false, 1065), (1412, false, 1345), (1414, false, 1345), (1420, false, 1345), (1422, false, 1345), (1636, false, 2410), (1637, false, 2410), (1638, false, 2410), (1640, false, 2410), (1641, false, 2410), (1644, false, 2410), (1645, false, 2410), (1646, false, 2410), (1652, false, 2410), (1653, false, 1345), (1654, false, 2410), (1656, false, 1345), (1657, false, 1345), (1668, false, 1345), (1669, false, 1345), (1670, false, 1345), (1672, false, 1345), (1673, false, 1345), (1676, false, 1345), (1677, false, 1345), (1678, false, 1345), (1700, false, 2410), (1701, false, 1140), (1702, false, 2410), (1704, false, 1140), (1705, false, 1140), (1708, false, 2410), (1709, false, 1140), (1710, false, 2410), (1716, false, 2205), (1717, false, 1140), (1718, false, 2205), (1720, false, 1140), (1721, false, 1140), (1764, false, 1065), (1765, false, 1065), (1766, false, 1065), (1768, false, 1065), (1769, false, 1065), (1772, false, 1065), (1773, false, 1065), (1774, false, 1065), (1780, false, 1065), (1782, false, 1065), (1892, false, 2410), (1894, false, 2410), (1896, false, 1065), (1900, false, 2410), (1902, false, 2410), (1908, false, 2130), (1910, false, 2130), (1912, false, 1065), (1924, false, 1345), (1926, false, 1345), (1932, false, 1345), (1934, false, 1345), (1956, false, 2335), (1958, false, 2335), (1960, false, 1065), (1964, false, 2335), (1966, false, 2335), (1972, false, 2130), (1974, false, 2130), (1976, false, 1065)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R351J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
