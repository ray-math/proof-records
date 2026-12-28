import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse10)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (21, true, 2), (22, true, 2), (23, true, 2), (32, true, 6), (34, true, 6), (36, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 12), (45, true, 34), (46, true, 82), (47, true, 28), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 12), (53, true, 32), (58, true, 6), (59, true, 6), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 6), (64, true, 6), (65, true, 12), (66, true, 2), (67, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (73, true, 22), (75, true, 2), (76, true, 2), (77, true, 2), (83, true, 4), (84, true, 2), (85, true, 6), (86, true, 12), (89, true, 6), (90, true, 12), (91, true, 12), (99, true, 3), (130, true, 34), (131, false, 82), (132, true, 26), (133, false, 28), (134, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse10)
    (cert := [(0, true, 7), (4, true, 9), (7, true, 2), (8, true, 8), (9, true, 5), (10, true, 8), (11, true, 2), (12, true, 9), (15, true, 7), (16, true, 5), (17, true, 5), (18, true, 2), (19, true, 2), (20, true, 2), (23, true, 1), (24, true, 2), (25, true, 1), (26, true, 1), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 1), (35, true, 1), (37, true, 1), (40, true, 1), (42, true, 4), (43, true, 5), (44, true, 2), (45, true, 5), (46, true, 67), (47, true, 18), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 11), (54, true, 5), (55, true, 9), (56, true, 1), (57, true, 9), (59, true, 3), (60, true, 9), (61, true, 1), (63, true, 3), (64, true, 1), (65, true, 13), (66, true, 1), (67, true, 9), (69, true, 9), (70, true, 8), (72, true, 8), (74, true, 2), (75, true, 5), (76, true, 5), (78, true, 2), (79, true, 2), (80, true, 1), (81, true, 1), (82, true, 2), (84, true, 3), (85, true, 1), (86, true, 13), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 13), (91, true, 11), (92, true, 2), (93, true, 2), (94, true, 1), (95, true, 1), (96, true, 2), (97, true, 2), (98, true, 2), (100, true, 1), (101, true, 4), (102, true, 7), (103, true, 7), (104, true, 9), (105, true, 9), (106, true, 5), (107, true, 4), (108, true, 2), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (129, true, 2), (130, true, 5), (131, false, 67), (132, true, 25), (133, false, 18), (134, true, 14)])
    (bcert := [(1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1389, false, 2), (1390, false, 2), (1396, false, 2), (1398, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1416, false, 2), (1420, false, 2), (1421, false, 2), (1422, false, 2), (1444, false, 2), (1446, false, 2), (1452, false, 2), (1454, false, 2), (1508, false, 2), (1510, false, 2), (1512, false, 2), (1516, false, 2), (1518, false, 2), (1524, false, 2), (1526, false, 2), (1528, false, 2), (1540, false, 2), (1542, false, 2), (1544, false, 2), (1548, false, 2), (1550, false, 2), (1636, false, 2), (1637, false, 2), (1638, false, 2), (1640, false, 2), (1644, false, 2), (1645, false, 2), (1646, false, 2), (1652, false, 2), (1654, false, 2), (1656, false, 2), (1668, false, 2), (1669, false, 2), (1670, false, 2), (1672, false, 2), (1676, false, 2), (1677, false, 2), (1678, false, 2), (1700, false, 2), (1702, false, 2), (1708, false, 2), (1710, false, 2), (1764, false, 2), (1766, false, 2), (1768, false, 2), (1772, false, 2), (1774, false, 2), (1780, false, 2), (1782, false, 2), (1784, false, 2), (1796, false, 2), (1798, false, 2), (1800, false, 2), (1804, false, 2), (1806, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse10_subset r hr


end ProofLab.Erdos1011N41
