import ProofLab.Erdos1011N41S10A4L7R247J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (3, true, 45), (4, true, 7), (7, true, 33), (9, true, 7), (10, true, 19), (11, true, 7), (13, true, 7), (14, true, 33), (15, true, 7), (16, true, 7), (17, true, 7), (19, true, 26), (20, true, 7), (23, true, 7), (24, true, 7), (27, true, 14), (29, true, 7), (30, true, 7), (32, true, 14), (33, true, 7), (34, true, 7), (35, true, 105), (43, true, 14), (46, true, 14), (52, true, 14), (54, true, 14), (55, true, 157), (56, true, 14), (57, true, 14), (58, true, 14), (59, true, 12), (60, true, 12), (61, true, 2), (62, true, 14), (63, true, 14), (64, true, 14), (65, true, 7), (66, true, 7), (67, true, 12), (68, true, 2), (69, true, 14), (70, true, 14), (72, true, 28), (73, true, 14), (74, true, 7), (75, true, 7), (78, true, 14), (79, true, 4), (81, true, 19), (82, true, 5), (84, true, 14), (85, true, 22), (87, true, 3), (88, true, 3), (89, true, 14), (91, true, 14), (94, true, 14), (96, true, 14), (98, true, 7), (100, true, 7), (101, true, 7), (103, true, 7), (104, true, 7), (112, false, 157), (113, false, 12), (117, false, 105)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse0)
    (cert := [(2, true, 6), (3, true, 8), (4, true, 2), (5, true, 2), (6, true, 4), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 4), (12, true, 2), (13, true, 2), (14, true, 6), (16, true, 2), (17, true, 2), (19, true, 4), (22, true, 2), (28, true, 2), (29, true, 2), (32, true, 2), (33, true, 2), (36, true, 18), (37, true, 16), (41, true, 2), (45, true, 2), (50, true, 2), (53, true, 2), (55, true, 30), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 4), (73, true, 2), (75, true, 2), (77, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (87, true, 4), (89, true, 2), (90, true, 2), (93, true, 2), (97, true, 2), (98, true, 1), (100, true, 2), (101, true, 18), (103, true, 2), (104, true, 2), (112, false, 30), (113, false, 2), (117, true, 18), (118, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse0)
    (cert := [(0, true, 133), (1, true, 58), (3, true, 163), (4, true, 21), (5, true, 12), (7, true, 163), (9, true, 35), (10, true, 70), (12, true, 133), (13, true, 70), (14, true, 163), (16, true, 70), (17, true, 70), (18, true, 28), (19, true, 58), (21, true, 35), (24, true, 49), (25, true, 35), (26, true, 35), (27, true, 70), (31, true, 49), (32, true, 70), (33, true, 70), (38, true, 98), (39, true, 98), (42, true, 49), (44, true, 49), (51, true, 49), (53, true, 49), (55, true, 553), (56, true, 70), (57, true, 49), (58, true, 70), (60, true, 70), (62, true, 49), (63, true, 49), (64, true, 49), (65, true, 49), (67, true, 58), (68, true, 12), (69, true, 49), (70, true, 84), (71, true, 59), (72, true, 81), (73, true, 49), (74, true, 28), (76, true, 21), (77, true, 58), (78, true, 12), (79, true, 69), (80, true, 2), (82, true, 69), (83, true, 70), (86, true, 35), (87, true, 70), (88, true, 35), (89, true, 49), (90, true, 42), (92, true, 7), (93, true, 70), (95, true, 14), (97, true, 49), (98, true, 14), (99, true, 21), (100, true, 133), (101, true, 133), (102, true, 84), (103, true, 133), (104, true, 70), (105, true, 105), (106, true, 35), (107, true, 35), (108, true, 35), (109, true, 35), (110, true, 35), (111, true, 35), (112, false, 553), (118, true, 196)])
    (bcert := [(1132, false, 70), (1133, false, 70), (1134, false, 70), (1164, false, 70), (1165, false, 70), (1166, false, 70), (1196, false, 70), (1198, false, 70), (1260, false, 70), (1261, false, 70), (1262, false, 70), (1292, false, 70), (1293, false, 70), (1294, false, 70), (1324, false, 35), (1326, false, 35), (1380, false, 70), (1381, false, 70), (1382, false, 70), (1384, false, 70), (1385, false, 70), (1388, false, 35), (1390, false, 35), (1396, false, 70), (1397, false, 70), (1398, false, 35), (1400, false, 70), (1401, false, 70), (1412, false, 70), (1413, false, 35), (1414, false, 70), (1416, false, 35), (1417, false, 35), (1420, false, 35), (1422, false, 35), (1444, false, 70), (1446, false, 70), (1448, false, 70), (1452, false, 35), (1454, false, 35), (1460, false, 70), (1462, false, 35), (1464, false, 70), (1508, false, 70), (1509, false, 70), (1510, false, 35), (1512, false, 70), (1513, false, 70), (1524, false, 70), (1525, false, 70), (1526, false, 35), (1528, false, 70), (1540, false, 35), (1541, false, 35), (1542, false, 35), (1544, false, 35), (1572, false, 70), (1574, false, 35), (1576, false, 70), (1588, false, 70), (1636, false, 70), (1637, false, 70), (1638, false, 70), (1640, false, 70), (1641, false, 70), (1644, false, 35), (1645, false, 35), (1646, false, 35), (1652, false, 70), (1653, false, 70), (1654, false, 70), (1656, false, 70), (1657, false, 70), (1668, false, 70), (1669, false, 70), (1670, false, 70), (1672, false, 70), (1673, false, 70), (1676, false, 35), (1677, false, 35), (1678, false, 35), (1700, false, 70), (1702, false, 70), (1704, false, 35), (1708, false, 35), (1710, false, 35), (1716, false, 35), (1718, false, 35), (1720, false, 35), (1764, false, 70), (1765, false, 70), (1766, false, 70), (1768, false, 70), (1769, false, 70), (1772, false, 35), (1773, false, 35), (1774, false, 35), (1780, false, 70), (1781, false, 70), (1782, false, 70), (1784, false, 70), (1796, false, 70), (1797, false, 70), (1798, false, 70), (1800, false, 70), (1804, false, 35), (1828, false, 35), (1830, false, 35), (1832, false, 35), (1844, false, 35), (1892, false, 35), (1894, false, 35), (1924, false, 35), (1926, false, 35), (1956, false, 35), (1958, false, 35)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse0)
    (cert := [(40, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (114, false, 1), (116, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
