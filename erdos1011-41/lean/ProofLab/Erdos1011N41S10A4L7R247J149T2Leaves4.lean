import ProofLab.Erdos1011N41S10A4L7R247J149T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse4)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 26), (7, true, 10), (10, true, 5), (13, true, 10), (14, true, 20), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 6), (24, true, 5), (28, true, 10), (31, true, 5), (32, true, 10), (35, true, 10), (37, true, 5), (39, true, 5), (41, true, 5), (42, true, 5), (45, true, 10), (47, true, 10), (49, true, 5), (58, true, 10), (59, true, 16), (60, true, 26), (61, true, 16), (62, true, 2), (63, true, 8), (64, true, 5), (65, true, 5), (67, true, 5), (68, true, 5), (70, true, 26), (71, true, 10), (73, true, 5), (74, true, 5), (75, true, 6), (77, true, 6), (78, true, 8), (80, true, 5), (81, true, 5), (84, true, 10), (87, true, 20), (89, true, 10), (90, true, 14), (92, true, 6), (95, true, 5), (98, true, 5), (100, true, 5), (101, true, 5), (104, true, 5), (106, true, 10), (108, true, 10), (109, true, 10), (110, true, 10), (118, true, 10), (120, true, 58), (121, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse4)
    (cert := [(0, true, 9), (4, true, 28), (5, true, 18), (7, true, 18), (8, true, 28), (10, true, 18), (13, true, 18), (14, true, 18), (17, true, 18), (18, true, 18), (20, true, 10), (23, true, 9), (28, true, 12), (29, true, 6), (30, true, 9), (32, true, 18), (34, true, 10), (36, true, 8), (38, true, 9), (39, true, 9), (40, true, 9), (43, true, 9), (46, true, 18), (48, true, 9), (50, true, 18), (51, true, 18), (52, true, 46), (53, true, 28), (57, true, 18), (62, true, 18), (64, true, 9), (65, true, 9), (66, true, 9), (69, true, 9), (71, true, 16), (72, true, 2), (73, true, 9), (74, true, 9), (76, true, 36), (80, true, 9), (82, true, 9), (85, true, 18), (86, true, 10), (87, true, 18), (88, true, 8), (89, true, 18), (91, true, 4), (92, true, 2), (93, true, 28), (94, true, 2), (95, true, 9), (97, true, 9), (100, true, 9), (102, true, 9), (104, true, 9), (106, true, 18), (107, true, 18), (109, true, 18), (110, true, 18), (119, true, 82), (120, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse4)
    (cert := [(0, true, 45), (3, true, 25), (4, true, 112), (6, true, 22), (7, true, 15), (9, true, 15), (10, true, 50), (11, true, 8), (12, true, 20), (13, true, 30), (14, true, 112), (15, true, 25), (16, true, 25), (17, true, 30), (18, true, 30), (19, true, 62), (21, true, 10), (22, true, 10), (23, true, 5), (25, true, 20), (26, true, 5), (27, true, 15), (29, true, 30), (31, true, 5), (32, true, 19), (33, true, 11), (35, true, 10), (36, true, 20), (38, true, 5), (39, true, 5), (41, true, 5), (44, true, 5), (47, true, 30), (48, true, 5), (50, true, 30), (51, true, 30), (54, true, 97), (55, true, 112), (56, true, 112), (57, true, 30), (62, true, 30), (64, true, 5), (65, true, 5), (67, true, 5), (69, true, 5), (71, true, 30), (73, true, 5), (74, true, 25), (79, true, 60), (80, true, 5), (82, true, 5), (83, true, 30), (86, true, 7), (87, true, 51), (88, true, 2), (89, true, 30), (93, true, 30), (94, true, 30), (96, true, 5), (99, true, 5), (100, true, 25), (103, true, 5), (104, true, 5), (105, true, 10), (106, true, 50), (107, true, 50), (108, true, 50), (109, true, 50), (110, true, 30), (111, true, 60), (112, true, 20), (113, true, 20), (114, true, 20), (115, true, 20), (116, true, 20), (117, true, 20), (119, true, 60), (120, true, 321)])
    (bcert := [(1132, false, 40), (1133, false, 40), (1134, false, 40), (1164, false, 40), (1165, false, 40), (1166, false, 40), (1196, false, 40), (1198, false, 40), (1260, false, 40), (1261, false, 40), (1262, false, 40), (1292, false, 40), (1293, false, 40), (1294, false, 40), (1324, false, 20), (1326, false, 20), (1380, false, 40), (1381, false, 40), (1382, false, 40), (1384, false, 40), (1385, false, 40), (1388, false, 20), (1390, false, 20), (1396, false, 40), (1397, false, 40), (1398, false, 20), (1400, false, 40), (1401, false, 40), (1412, false, 40), (1413, false, 20), (1414, false, 40), (1416, false, 20), (1417, false, 20), (1420, false, 20), (1422, false, 20), (1444, false, 40), (1446, false, 40), (1448, false, 40), (1452, false, 20), (1454, false, 20), (1460, false, 40), (1462, false, 20), (1464, false, 40), (1508, false, 40), (1509, false, 40), (1510, false, 20), (1512, false, 40), (1513, false, 40), (1524, false, 40), (1525, false, 40), (1526, false, 20), (1528, false, 40), (1540, false, 20), (1541, false, 20), (1542, false, 20), (1544, false, 20), (1572, false, 40), (1574, false, 20), (1576, false, 40), (1588, false, 40), (1636, false, 40), (1637, false, 40), (1638, false, 40), (1640, false, 40), (1641, false, 40), (1644, false, 20), (1645, false, 20), (1646, false, 20), (1652, false, 40), (1653, false, 40), (1654, false, 40), (1656, false, 40), (1657, false, 40), (1668, false, 40), (1669, false, 40), (1670, false, 40), (1672, false, 40), (1673, false, 40), (1676, false, 20), (1677, false, 20), (1678, false, 20), (1700, false, 40), (1702, false, 40), (1704, false, 20), (1708, false, 20), (1710, false, 20), (1716, false, 20), (1718, false, 20), (1720, false, 20), (1764, false, 40), (1765, false, 40), (1766, false, 40), (1768, false, 40), (1769, false, 40), (1772, false, 20), (1773, false, 20), (1774, false, 20), (1780, false, 40), (1781, false, 40), (1782, false, 40), (1784, false, 40), (1796, false, 40), (1797, false, 40), (1798, false, 40), (1800, false, 40), (1804, false, 20), (1828, false, 20), (1830, false, 20), (1832, false, 20), (1844, false, 20), (1892, false, 20), (1894, false, 20), (1924, false, 20), (1926, false, 20), (1956, false, 20), (1958, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
