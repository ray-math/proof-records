import ProofLab.Erdos1011SparseS10A5L9B2R477J85T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R477J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 477 85 2 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 477 85 2 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R477J85t2_sparse0)
    (cert := [(0, true, 982), (2, true, 91), (3, true, 268), (4, true, 126), (6, true, 856), (7, true, 337), (10, true, 475), (11, true, 239), (12, true, 676), (16, true, 510), (17, true, 809), (19, true, 856), (20, true, 510), (21, true, 3186), (22, true, 683), (23, true, 510), (24, true, 809), (25, true, 2966), (27, true, 255), (28, true, 126), (30, true, 306), (33, true, 230), (34, true, 116), (36, true, 255), (37, true, 47), (38, true, 32), (40, true, 255), (44, true, 2330), (46, true, 32), (49, true, 255), (50, true, 306), (52, true, 306), (55, true, 255), (56, true, 47), (58, true, 85), (60, true, 252), (61, true, 428), (63, true, 306), (64, true, 204), (65, true, 102), (66, true, 35), (67, true, 271), (70, true, 306), (73, true, 510), (74, true, 102), (75, true, 204), (77, true, 255), (80, true, 255), (83, true, 419), (85, true, 346), (86, true, 28), (87, true, 19), (90, true, 255), (91, true, 126), (92, true, 255), (95, true, 384), (97, true, 381), (98, true, 173), (100, true, 126), (103, true, 51), (104, true, 204), (107, true, 982), (108, true, 856), (109, true, 856), (110, true, 510), (111, true, 519), (112, true, 47), (113, true, 32), (115, true, 32), (116, true, 47), (117, true, 47), (118, true, 126), (119, true, 173), (120, true, 126), (121, true, 299), (122, true, 220), (124, true, 47), (125, true, 126), (126, true, 126), (127, true, 47), (128, true, 126), (129, false, 2330)])
    (bcert := [(1126, false, 220), (1134, false, 220), (1142, false, 220), (1156, false, 299), (1157, false, 299), (1160, false, 299), (1161, false, 299), (1164, false, 299), (1165, false, 126), (1190, false, 220), (1198, false, 94), (1206, false, 94), (1254, false, 220), (1262, false, 220), (1284, false, 299), (1285, false, 126), (1288, false, 126), (1289, false, 126), (1292, false, 299), (1382, false, 220), (1390, false, 220), (1412, false, 299), (1420, false, 299), (1446, false, 94), (1454, false, 94), (1636, false, 519), (1637, false, 519), (1638, false, 220), (1640, false, 519), (1641, false, 519), (1644, false, 519), (1645, false, 299), (1646, false, 220), (1652, false, 519), (1653, false, 519), (1654, false, 126), (1656, false, 519), (1657, false, 519), (1668, false, 299), (1676, false, 299), (1700, false, 519), (1701, false, 393), (1702, false, 126), (1704, false, 393), (1705, false, 393), (1708, false, 299), (1709, false, 173), (1716, false, 393), (1717, false, 393), (1720, false, 393), (1721, false, 393), (1764, false, 519), (1765, false, 393), (1766, false, 220), (1768, false, 393), (1769, false, 393), (1772, false, 519), (1773, false, 173), (1774, false, 220), (1780, false, 393), (1781, false, 393), (1784, false, 393), (1785, false, 393), (1796, false, 299), (1804, false, 299), (1892, false, 519), (1894, false, 220), (1896, false, 173), (1900, false, 519), (1902, false, 220), (1908, false, 173), (1912, false, 173), (1924, false, 299), (1932, false, 299), (1956, false, 299), (1960, false, 173), (1964, false, 299), (1972, false, 173), (1976, false, 173)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R477J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 477 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 477 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R477J85t2_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (5, true, 44), (8, true, 22), (12, true, 44), (13, true, 22), (14, true, 22), (15, true, 44), (20, true, 22), (23, true, 44), (24, true, 36), (25, true, 44), (26, true, 66), (27, true, 8), (29, true, 44), (31, true, 22), (32, true, 44), (35, true, 8), (39, true, 8), (47, true, 528), (49, true, 8), (50, true, 110), (52, true, 44), (53, true, 22), (54, true, 44), (55, true, 8), (57, true, 4), (58, true, 42), (59, true, 44), (60, true, 28), (62, true, 110), (64, true, 110), (66, true, 44), (67, true, 44), (68, true, 22), (69, true, 44), (70, true, 22), (71, true, 44), (72, true, 220), (76, true, 8), (78, true, 8), (81, true, 16), (82, true, 14), (84, true, 44), (85, true, 44), (89, true, 2), (90, true, 6), (93, true, 8), (94, true, 44), (96, true, 44), (97, true, 30), (103, true, 8), (106, true, 47), (107, true, 44), (130, false, 528)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R477J85t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 477 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 477 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R477J85t2_sparse0)
    (cert := [(0, true, 950), (2, true, 380), (3, true, 210), (4, true, 170), (6, true, 950), (7, true, 62), (9, true, 228), (11, true, 380), (12, true, 950), (14, true, 200), (15, true, 200), (16, true, 180), (17, true, 950), (18, true, 380), (20, true, 20), (21, true, 740), (24, true, 950), (25, true, 590), (27, true, 280), (28, true, 210), (29, true, 152), (36, true, 280), (41, true, 280), (42, true, 83), (43, true, 360), (45, true, 380), (48, true, 380), (49, true, 280), (51, true, 152), (54, true, 152), (55, true, 280), (58, true, 590), (60, true, 30), (61, true, 40), (63, true, 152), (65, true, 152), (66, true, 152), (71, true, 152), (73, true, 380), (74, true, 76), (75, true, 76), (76, true, 80), (77, true, 200), (79, true, 280), (84, true, 270), (85, true, 390), (88, true, 180), (90, true, 280), (93, true, 280), (94, true, 380), (96, true, 100), (97, true, 180), (98, true, 83), (99, true, 180), (101, true, 62), (102, true, 28), (105, true, 100), (107, true, 950), (108, true, 588), (109, true, 740), (110, true, 380), (111, true, 1057), (114, true, 83), (119, true, 83), (121, true, 487), (122, true, 570), (123, true, 360), (125, true, 210), (129, true, 380), (130, true, 380)])
    (bcert := [(1126, false, 570), (1134, false, 570), (1142, false, 570), (1156, false, 487), (1157, false, 487), (1160, false, 487), (1161, false, 487), (1164, false, 487), (1165, false, 487), (1190, false, 570), (1198, false, 570), (1206, false, 360), (1254, false, 570), (1262, false, 570), (1270, false, 570), (1284, false, 487), (1285, false, 487), (1288, false, 487), (1289, false, 487), (1292, false, 487), (1293, false, 487), (1382, false, 570), (1390, false, 570), (1412, false, 487), (1420, false, 487), (1446, false, 210), (1454, false, 210), (1636, false, 1057), (1637, false, 1057), (1638, false, 570), (1640, false, 1057), (1641, false, 1057), (1644, false, 1057), (1645, false, 697), (1646, false, 570), (1652, false, 1057), (1653, false, 1057), (1654, false, 210), (1656, false, 1057), (1657, false, 1057), (1668, false, 487), (1669, false, 127), (1672, false, 127), (1673, false, 127), (1676, false, 487), (1677, false, 127), (1700, false, 1057), (1701, false, 847), (1702, false, 210), (1704, false, 847), (1705, false, 847), (1708, false, 697), (1709, false, 487), (1710, false, 210), (1716, false, 847), (1717, false, 847), (1720, false, 847), (1721, false, 847), (1764, false, 1057), (1765, false, 697), (1766, false, 570), (1768, false, 697), (1769, false, 697), (1772, false, 1057), (1773, false, 697), (1774, false, 570), (1780, false, 697), (1781, false, 697), (1782, false, 210), (1784, false, 697), (1785, false, 697), (1796, false, 487), (1797, false, 127), (1800, false, 127), (1801, false, 127), (1804, false, 487), (1805, false, 127), (1892, false, 1057), (1894, false, 570), (1896, false, 847), (1900, false, 1057), (1902, false, 570), (1908, false, 847), (1912, false, 847), (1924, false, 487), (1932, false, 487), (1956, false, 1057), (1958, false, 210), (1960, false, 847), (1964, false, 697), (1966, false, 210), (1972, false, 847), (1976, false, 847)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

