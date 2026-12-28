import ProofLab.Erdos1011N41S10A5L9R479J85T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R479J85t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R479J85t2_sparse2)
    (cert := [(3, true, 1), (4, true, 1), (8, true, 1), (9, true, 1), (11, true, 1), (13, true, 1), (14, true, 1), (18, true, 1), (20, true, 1), (23, true, 1), (25, true, 1), (26, true, 1), (31, true, 1), (32, true, 1), (48, true, 1), (50, true, 9), (52, true, 2), (54, true, 1), (55, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (64, true, 1), (65, true, 1), (67, true, 2), (68, true, 2), (69, true, 4), (72, true, 1), (73, true, 1), (83, true, 1), (85, true, 1), (91, true, 1), (96, true, 1), (121, true, 1), (122, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R479J85t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R479J85t2_sparse2)
    (cert := [(0, true, 3798), (1, true, 1326), (2, true, 270), (5, true, 4270), (6, true, 1702), (7, true, 1006), (10, true, 854), (11, true, 2652), (12, true, 342), (13, true, 3978), (15, true, 2236), (16, true, 888), (17, true, 3882), (19, true, 2360), (21, true, 1910), (22, true, 4180), (24, true, 3882), (25, true, 3506), (26, true, 854), (27, true, 6), (28, true, 6), (29, true, 854), (30, true, 90), (33, true, 472), (34, true, 764), (35, true, 292), (36, true, 764), (37, true, 6), (38, true, 3416), (39, true, 854), (40, true, 3034), (41, true, 764), (42, true, 742), (43, true, 22), (44, true, 764), (45, true, 854), (46, true, 3416), (47, true, 6), (48, true, 3888), (49, true, 6), (51, true, 3596), (53, true, 472), (55, true, 2640), (56, true, 872), (58, true, 472), (60, true, 2622), (61, true, 890), (62, true, 854), (63, true, 12), (66, true, 90), (70, true, 3506), (71, true, 6), (72, true, 866), (73, true, 2646), (74, true, 854), (75, true, 12), (76, true, 96), (77, true, 286), (78, true, 854), (79, true, 12), (80, true, 854), (81, true, 6), (82, true, 6), (84, true, 12), (85, true, 3500), (86, true, 394), (87, true, 382), (88, true, 394), (89, true, 388), (90, true, 6), (92, true, 1747), (93, true, 3506), (94, true, 3416), (95, true, 3888), (96, true, 2652), (97, true, 1618), (98, true, 472), (99, true, 472), (100, true, 854), (101, true, 90), (102, true, 854), (103, true, 382), (104, true, 854), (105, true, 854), (106, true, 382), (107, true, 382), (108, true, 382), (109, true, 382), (110, true, 764), (111, true, 472), (112, true, 382), (113, true, 90), (114, true, 382), (115, true, 292), (116, true, 472), (118, true, 3416), (119, true, 3028), (120, true, 3416), (121, true, 3888), (122, true, 3596)])
    (bcert := [(1156, false, 854), (1157, false, 854), (1158, false, 854), (1160, false, 854), (1161, false, 382), (1164, false, 854), (1165, false, 472), (1166, false, 854), (1284, false, 854), (1285, false, 472), (1286, false, 854), (1288, false, 472), (1292, false, 854), (1293, false, 472), (1294, false, 854), (1412, false, 854), (1414, false, 854), (1416, false, 90), (1420, false, 854), (1422, false, 854), (1636, false, 1146), (1637, false, 1146), (1638, false, 1146), (1640, false, 1146), (1641, false, 1146), (1644, false, 1146), (1645, false, 292), (1646, false, 1146), (1652, false, 1146), (1653, false, 1146), (1654, false, 472), (1656, false, 1146), (1657, false, 1146), (1668, false, 382), (1700, false, 1146), (1701, false, 1146), (1702, false, 382), (1704, false, 1146), (1705, false, 1146), (1708, false, 382), (1710, false, 382), (1716, false, 1146), (1717, false, 1146), (1718, false, 382), (1720, false, 1146), (1721, false, 1146), (1764, false, 1146), (1765, false, 292), (1766, false, 1146), (1768, false, 764), (1769, false, 292), (1772, false, 1146), (1773, false, 292), (1774, false, 1146), (1780, false, 472), (1782, false, 472), (1784, false, 472), (1892, false, 1146), (1894, false, 382), (1896, false, 1146), (1900, false, 382), (1902, false, 382), (1908, false, 1146), (1912, false, 1146), (1956, false, 1146), (1960, false, 1146), (1972, false, 1146), (1976, false, 1146)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
