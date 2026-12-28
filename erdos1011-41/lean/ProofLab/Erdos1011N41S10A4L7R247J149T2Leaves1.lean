import ProofLab.Erdos1011N41S10A4L7R247J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse1)
    (cert := [(28, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (117, false, 1), (118, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse1)
    (cert := [(0, true, 3), (1, true, 7), (2, true, 31), (3, true, 6), (4, true, 5), (5, true, 31), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 31), (12, true, 12), (13, true, 12), (14, true, 19), (17, true, 9), (21, true, 12), (23, true, 9), (25, true, 12), (27, true, 12), (29, true, 12), (30, true, 31), (31, true, 12), (32, true, 9), (34, true, 6), (35, true, 3), (36, true, 3), (37, true, 6), (42, true, 3), (43, true, 6), (45, true, 102), (47, true, 12), (48, true, 9), (50, true, 3), (51, true, 9), (56, true, 12), (59, true, 9), (60, true, 9), (61, true, 9), (63, true, 9), (65, true, 12), (66, true, 9), (67, true, 9), (72, true, 5), (73, true, 19), (74, true, 9), (75, true, 3), (76, true, 6), (77, true, 12), (83, true, 7), (84, true, 17), (86, true, 12), (89, true, 7), (90, true, 5), (92, true, 12), (93, true, 9), (94, true, 9), (96, true, 9), (98, true, 6), (99, true, 3), (100, true, 3), (101, true, 3), (103, true, 12), (104, true, 12), (105, true, 12), (106, true, 12), (107, true, 12), (115, false, 102), (117, true, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse1)
    (cert := [(0, true, 18), (3, true, 2), (4, true, 16), (5, true, 37), (6, true, 14), (7, true, 16), (9, true, 18), (10, true, 16), (11, true, 18), (12, true, 16), (13, true, 16), (15, true, 21), (18, true, 14), (19, true, 2), (21, true, 16), (22, true, 12), (23, true, 2), (25, true, 16), (26, true, 16), (33, true, 14), (34, true, 14), (36, true, 4), (38, true, 10), (43, true, 8), (44, true, 6), (45, true, 116), (47, true, 16), (48, true, 14), (50, true, 16), (53, true, 39), (54, true, 39), (55, true, 39), (56, true, 13), (57, true, 3), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 14), (64, true, 16), (66, true, 14), (67, true, 16), (69, true, 21), (71, true, 11), (74, true, 14), (75, true, 12), (76, true, 2), (77, true, 2), (79, true, 14), (81, true, 9), (85, true, 23), (86, true, 16), (88, true, 8), (89, true, 3), (91, true, 21), (93, true, 14), (94, true, 4), (95, true, 10), (96, true, 16), (97, true, 8), (99, true, 6), (100, true, 6), (101, true, 2), (103, true, 18), (104, true, 4), (105, true, 4), (106, true, 18), (107, true, 16), (108, true, 6), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (115, false, 116), (116, true, 117)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1134, false, 4), (1164, false, 4), (1165, false, 4), (1166, false, 4), (1196, false, 4), (1198, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 2), (1292, false, 4), (1293, false, 4), (1294, false, 2), (1324, false, 2), (1326, false, 2), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1385, false, 4), (1388, false, 2), (1389, false, 2), (1390, false, 2), (1396, false, 4), (1397, false, 4), (1398, false, 2), (1400, false, 4), (1401, false, 4), (1412, false, 4), (1413, false, 4), (1414, false, 4), (1416, false, 4), (1417, false, 4), (1420, false, 2), (1421, false, 2), (1422, false, 2), (1444, false, 4), (1446, false, 4), (1448, false, 2), (1452, false, 2), (1454, false, 2), (1460, false, 2), (1462, false, 2), (1464, false, 2), (1508, false, 4), (1509, false, 4), (1510, false, 2), (1512, false, 4), (1513, false, 4), (1516, false, 2), (1517, false, 2), (1524, false, 4), (1525, false, 4), (1526, false, 2), (1528, false, 4), (1540, false, 4), (1541, false, 4), (1542, false, 2), (1544, false, 4), (1548, false, 2), (1572, false, 2), (1574, false, 2), (1576, false, 2), (1588, false, 2), (1636, false, 4), (1637, false, 4), (1638, false, 4), (1640, false, 4), (1641, false, 4), (1644, false, 2), (1646, false, 2), (1652, false, 4), (1653, false, 4), (1654, false, 4), (1656, false, 4), (1657, false, 4), (1668, false, 4), (1669, false, 2), (1670, false, 4), (1672, false, 2), (1673, false, 2), (1676, false, 2), (1678, false, 2), (1700, false, 4), (1702, false, 4), (1704, false, 4), (1708, false, 2), (1710, false, 2), (1716, false, 4), (1718, false, 4), (1720, false, 4), (1764, false, 4), (1765, false, 4), (1766, false, 4), (1768, false, 4), (1769, false, 4), (1780, false, 4), (1781, false, 4), (1782, false, 4), (1784, false, 4), (1796, false, 2), (1797, false, 2), (1798, false, 2), (1800, false, 2), (1828, false, 4), (1830, false, 4), (1832, false, 4), (1844, false, 4), (1892, false, 2), (1894, false, 2), (1924, false, 2), (1926, false, 2), (1956, false, 2), (1958, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse1)
    (cert := [(1, true, 11), (14, true, 11), (16, true, 10), (20, true, 10), (24, true, 10), (27, true, 10), (46, true, 11), (47, true, 10), (49, true, 11), (51, true, 10), (52, true, 40), (58, true, 10), (64, true, 10), (68, true, 1), (69, true, 1), (70, true, 11), (73, true, 7), (78, true, 10), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 11), (84, true, 2), (85, true, 4), (87, true, 10), (92, true, 20), (102, true, 5), (115, true, 11), (116, false, 11), (120, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
