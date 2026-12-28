import ProofLab.Erdos1011N41S10A5L9R471J85T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse4)
    (cert := [(0, true, 40), (1, true, 20), (3, true, 35), (4, true, 6), (5, true, 20), (8, true, 20), (10, true, 39), (11, true, 40), (12, true, 10), (13, true, 43), (14, true, 21), (15, true, 25), (16, true, 24), (19, true, 15), (20, true, 1), (22, true, 12), (23, true, 19), (24, true, 15), (25, true, 1), (26, true, 14), (27, true, 40), (28, true, 25), (29, true, 15), (31, true, 20), (32, true, 4), (34, true, 1), (35, true, 1), (37, true, 15), (38, true, 12), (39, true, 15), (41, true, 12), (42, true, 40), (43, true, 40), (45, true, 12), (48, true, 35), (50, true, 12), (51, true, 2), (52, true, 10), (54, true, 12), (56, true, 8), (57, true, 4), (58, true, 8), (59, true, 8), (60, true, 16), (61, true, 40), (62, true, 15), (63, true, 10), (64, true, 15), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 35), (69, true, 8), (70, true, 7), (71, true, 15), (72, true, 10), (73, true, 5), (74, true, 20), (77, true, 15), (78, true, 10), (79, true, 2), (80, true, 3), (82, true, 5), (83, true, 39), (84, true, 40), (85, true, 28), (86, true, 20), (87, true, 34), (88, true, 10), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 15), (93, true, 14), (94, true, 5), (95, true, 15), (96, true, 14), (97, true, 1), (98, true, 5), (100, true, 20), (101, true, 80), (102, false, 10), (103, false, 40), (104, false, 5), (105, true, 79)])
    (bcert := [(1132, false, 20), (1133, false, 20), (1134, false, 20), (1156, false, 29), (1157, false, 29), (1158, false, 29), (1160, false, 29), (1161, false, 29), (1164, false, 15), (1165, false, 15), (1166, false, 15), (1196, false, 20), (1197, false, 20), (1198, false, 15), (1260, false, 20), (1261, false, 5), (1262, false, 20), (1284, false, 29), (1285, false, 14), (1286, false, 29), (1288, false, 14), (1289, false, 14), (1292, false, 15), (1294, false, 15), (1388, false, 20), (1390, false, 20), (1412, false, 29), (1414, false, 29), (1416, false, 24), (1420, false, 15), (1422, false, 15), (1452, false, 15), (1454, false, 15), (1636, false, 19), (1637, false, 19), (1638, false, 19), (1640, false, 19), (1641, false, 19), (1644, false, 5), (1645, false, 5), (1646, false, 5), (1652, false, 19), (1653, false, 18), (1654, false, 14), (1656, false, 18), (1657, false, 18), (1668, false, 14), (1669, false, 14), (1670, false, 14), (1672, false, 14), (1673, false, 14), (1700, false, 19), (1701, false, 19), (1702, false, 14), (1704, false, 19), (1705, false, 19), (1708, false, 5), (1709, false, 5), (1716, false, 18), (1717, false, 18), (1718, false, 13), (1720, false, 18), (1721, false, 18), (1764, false, 19), (1765, false, 4), (1766, false, 19), (1768, false, 4), (1769, false, 4), (1772, false, 5), (1774, false, 5), (1780, false, 5), (1781, false, 4), (1784, false, 4), (1785, false, 4), (1796, false, 14), (1798, false, 14), (1892, false, 19), (1894, false, 19), (1896, false, 14), (1900, false, 5), (1902, false, 5), (1908, false, 14), (1910, false, 14), (1912, false, 13), (1924, false, 14), (1926, false, 14), (1928, false, 9), (1956, false, 14), (1958, false, 14), (1960, false, 14), (1972, false, 13), (1974, false, 13), (1976, false, 13)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(782, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t2_sparse4)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 4), (3, true, 5), (5, true, 5), (6, true, 2), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 1), (13, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 3), (19, true, 4), (21, true, 3), (22, true, 5), (24, true, 4), (29, true, 3), (30, true, 1), (31, true, 5), (33, true, 5), (36, true, 44), (37, true, 4), (38, true, 8), (39, true, 4), (40, true, 3), (41, true, 5), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 5), (47, true, 1), (48, true, 11), (49, true, 8), (51, true, 4), (52, true, 4), (53, true, 8), (55, true, 3), (56, true, 5), (58, true, 16), (61, true, 20), (62, true, 4), (64, true, 4), (68, true, 12), (71, true, 4), (72, true, 4), (74, true, 2), (75, true, 5), (76, true, 4), (77, true, 1), (81, true, 4), (83, true, 5), (84, true, 2), (86, true, 5), (100, true, 5), (101, true, 1), (103, false, 20), (104, true, 5), (105, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
