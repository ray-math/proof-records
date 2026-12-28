import ProofLab.Erdos1011N41S10A4L7R247J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse3)
    (cert := [(1, true, 11), (17, true, 11), (19, true, 10), (26, true, 10), (29, true, 9), (31, true, 1), (33, true, 10), (43, true, 11), (47, true, 10), (50, true, 11), (54, true, 2), (56, true, 8), (57, true, 40), (63, true, 10), (71, true, 10), (76, true, 1), (77, true, 1), (78, true, 11), (80, true, 7), (88, true, 10), (93, true, 1), (94, true, 4), (95, true, 14), (96, true, 1), (98, true, 10), (102, true, 20), (115, true, 5), (134, true, 11), (135, false, 11), (141, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse3)
    (cert := [(0, true, 380), (1, true, 55), (2, true, 398), (3, true, 55), (5, true, 55), (6, true, 348), (7, true, 55), (8, true, 380), (9, true, 100), (10, true, 55), (11, true, 398), (13, true, 100), (14, true, 110), (15, true, 80), (16, true, 55), (17, true, 78), (20, true, 270), (21, true, 10), (23, true, 270), (24, true, 270), (26, true, 110), (28, true, 10), (30, true, 32), (31, true, 78), (34, true, 110), (36, true, 10), (38, true, 10), (40, true, 10), (42, true, 10), (43, true, 110), (44, true, 1446), (45, true, 110), (46, true, 458), (48, true, 110), (49, true, 10), (56, true, 110), (58, true, 1328), (59, true, 1158), (61, true, 110), (64, true, 10), (66, true, 10), (67, true, 10), (69, true, 10), (71, true, 110), (73, true, 10), (74, true, 110), (75, true, 110), (77, true, 78), (79, true, 4), (81, true, 138), (83, true, 10), (84, true, 55), (87, true, 10), (88, true, 110), (90, true, 55), (91, true, 55), (93, true, 12), (95, true, 208), (97, true, 110), (100, true, 60), (101, true, 160), (105, true, 10), (107, true, 55), (108, true, 10), (109, true, 90), (110, true, 50), (111, true, 80), (112, true, 10), (113, true, 55), (114, true, 10), (115, true, 45), (116, true, 380), (117, true, 370), (118, true, 380), (119, true, 380), (120, true, 110), (121, true, 695), (122, true, 210), (123, true, 55), (124, true, 55), (125, true, 55), (126, true, 55), (127, true, 210), (128, true, 55), (129, true, 215), (130, true, 210), (131, true, 270), (132, true, 210), (133, true, 60), (134, true, 110), (136, false, 1158), (137, true, 110), (139, true, 1446), (140, true, 458), (141, true, 1328)])
    (bcert := [(1132, false, 480), (1133, false, 480), (1134, false, 480), (1164, false, 480), (1165, false, 420), (1166, false, 480), (1196, false, 480), (1198, false, 480), (1260, false, 480), (1261, false, 480), (1262, false, 420), (1292, false, 420), (1293, false, 420), (1294, false, 420), (1324, false, 270), (1326, false, 210), (1380, false, 485), (1381, false, 485), (1382, false, 485), (1384, false, 485), (1385, false, 485), (1388, false, 270), (1389, false, 60), (1390, false, 270), (1396, false, 485), (1397, false, 485), (1398, false, 215), (1400, false, 485), (1401, false, 485), (1412, false, 485), (1413, false, 215), (1414, false, 485), (1416, false, 215), (1417, false, 215), (1420, false, 270), (1422, false, 270), (1444, false, 485), (1446, false, 485), (1448, false, 485), (1452, false, 270), (1454, false, 270), (1460, false, 485), (1462, false, 215), (1464, false, 485), (1508, false, 485), (1509, false, 485), (1510, false, 215), (1512, false, 485), (1513, false, 485), (1516, false, 60), (1517, false, 60), (1524, false, 485), (1525, false, 485), (1526, false, 215), (1528, false, 485), (1540, false, 215), (1541, false, 215), (1542, false, 215), (1544, false, 215), (1572, false, 485), (1574, false, 215), (1576, false, 485), (1580, false, 60), (1588, false, 485), (1636, false, 425), (1637, false, 425), (1638, false, 425), (1640, false, 425), (1641, false, 425), (1644, false, 210), (1645, false, 210), (1646, false, 210), (1652, false, 425), (1653, false, 425), (1654, false, 365), (1656, false, 425), (1657, false, 425), (1668, false, 425), (1669, false, 365), (1670, false, 425), (1672, false, 365), (1673, false, 365), (1676, false, 210), (1677, false, 150), (1678, false, 210), (1700, false, 425), (1702, false, 425), (1704, false, 215), (1708, false, 210), (1710, false, 210), (1716, false, 215), (1718, false, 155), (1720, false, 215), (1764, false, 425), (1765, false, 425), (1766, false, 365), (1768, false, 425), (1769, false, 425), (1772, false, 210), (1773, false, 210), (1774, false, 150), (1780, false, 425), (1781, false, 425), (1782, false, 365), (1784, false, 425), (1796, false, 365), (1797, false, 365), (1798, false, 365), (1800, false, 365), (1804, false, 150), (1828, false, 215), (1830, false, 155), (1832, false, 215), (1844, false, 215), (1892, false, 215), (1893, false, 5), (1894, false, 215), (1896, false, 5), (1897, false, 5), (1908, false, 5), (1909, false, 5), (1912, false, 5), (1924, false, 215), (1926, false, 215), (1956, false, 215), (1958, false, 215), (1960, false, 5), (1972, false, 5), (2020, false, 5), (2021, false, 5), (2024, false, 5), (2036, false, 5), (2084, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse3)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 28), (3, true, 14), (4, true, 14), (5, true, 14), (8, true, 14), (11, true, 28), (12, true, 4), (14, true, 14), (16, true, 14), (17, true, 14), (22, true, 6), (26, true, 14), (27, true, 6), (31, true, 14), (32, true, 14), (35, true, 4), (36, true, 2), (37, true, 6), (39, true, 6), (41, true, 6), (43, true, 14), (48, true, 14), (49, true, 6), (51, true, 14), (52, true, 14), (53, true, 28), (55, true, 14), (62, true, 14), (64, true, 6), (65, true, 2), (66, true, 4), (67, true, 6), (68, true, 6), (71, true, 14), (72, true, 6), (74, true, 6), (77, true, 14), (78, true, 14), (82, true, 4), (83, true, 2), (85, true, 4), (86, true, 2), (88, true, 14), (93, true, 28), (97, true, 14), (102, true, 14), (103, true, 14), (104, true, 4), (106, true, 2), (108, true, 6), (109, true, 6), (112, true, 6), (114, true, 6), (115, true, 1), (116, true, 14), (117, true, 14), (119, true, 4), (120, true, 14), (134, true, 14), (138, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t2_sparse3)
    (cert := [(18, true, 20), (19, true, 30), (25, true, 10), (26, true, 20), (29, true, 2), (30, true, 24), (31, true, 4), (32, true, 10), (34, true, 20), (47, true, 10), (48, true, 20), (54, true, 2), (55, true, 24), (56, true, 4), (60, true, 20), (61, true, 10), (63, true, 20), (70, true, 250), (71, true, 30), (81, true, 60), (89, true, 30), (92, true, 4), (96, true, 64), (99, true, 30), (103, true, 60), (115, true, 15), (136, true, 20), (137, false, 250)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
