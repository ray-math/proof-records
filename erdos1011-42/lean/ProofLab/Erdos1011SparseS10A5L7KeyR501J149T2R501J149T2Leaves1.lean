import ProofLab.Erdos1011SparseS10A5L7KeyR501J149T2R501J149T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], some (1 : Int), none⟩, ⟨[(820, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse1)
    (cert := [(85, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (173, false, 1), (175, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(808, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse1)
    (cert := [(85, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (173, false, 1), (174, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse1)
    (cert := [(0, true, 1330), (1, true, 730), (2, true, 1090), (3, true, 1374), (4, true, 1374), (5, true, 2493), (6, true, 1168), (7, true, 1299), (8, true, 246), (9, true, 1266), (10, true, 760), (11, true, 286), (12, true, 614), (13, true, 44), (14, true, 590), (15, true, 21), (16, true, 611), (17, true, 1222), (18, true, 44), (19, true, 44), (20, true, 44), (21, true, 54), (22, true, 54), (23, true, 44), (24, true, 230), (25, true, 381), (26, true, 44), (27, true, 44), (28, true, 44), (29, true, 54), (30, true, 54), (31, true, 108), (32, true, 54), (33, true, 108), (34, true, 44), (35, true, 44), (36, true, 44), (37, true, 54), (38, true, 44), (39, true, 44), (40, true, 44), (41, true, 44), (42, true, 44), (43, true, 54), (44, true, 108), (45, true, 54), (46, true, 108), (47, true, 54), (48, true, 108), (49, true, 108), (50, true, 54), (51, true, 108), (52, true, 1222), (53, true, 611), (54, true, 1271), (55, true, 611), (56, true, 32), (57, true, 268), (58, true, 206), (59, true, 1359), (60, true, 611), (61, true, 2395), (62, true, 611), (63, true, 54), (64, true, 665), (65, true, 1114), (66, true, 22), (67, true, 1222), (68, true, 1114), (69, true, 152), (70, true, 574), (71, true, 702), (72, true, 1222), (73, true, 974), (74, true, 248), (75, true, 1222), (76, true, 1222), (77, true, 1222), (78, true, 32), (82, true, 32), (83, true, 76), (84, true, 86), (86, true, 980), (87, true, 3681), (88, true, 1222), (89, true, 22), (93, true, 22), (94, true, 76), (98, true, 22), (99, true, 611), (100, true, 611), (101, true, 32), (102, true, 1052), (103, true, 693), (104, true, 88), (105, true, 32), (106, true, 32), (107, true, 54), (108, true, 32), (109, true, 32), (110, true, 76), (111, true, 86), (112, true, 32), (113, true, 32), (114, true, 32), (115, true, 54), (116, true, 54), (117, true, 611), (118, true, 1330), (119, true, 108), (120, true, 1374), (121, true, 1374), (122, true, 1222), (123, true, 108), (124, true, 44), (125, true, 54), (126, true, 54), (127, true, 54), (128, true, 44), (129, true, 54), (130, true, 44), (131, true, 54), (132, true, 54), (133, true, 54), (134, true, 108), (135, true, 54), (136, true, 32), (137, true, 22), (138, true, 44), (139, true, 54), (140, true, 32), (141, true, 32), (142, true, 76), (143, true, 86), (144, true, 22), (145, true, 22), (146, true, 76), (147, true, 22), (148, true, 32), (149, true, 32), (150, true, 32), (151, true, 54), (152, true, 32), (153, true, 32), (154, true, 76), (155, true, 86), (156, true, 32), (157, true, 32), (158, true, 32), (159, true, 54), (160, true, 54), (161, true, 54), (162, true, 54), (163, true, 22), (164, true, 32), (165, true, 32), (166, true, 22), (167, true, 44), (168, false, 1271), (169, false, 2395), (173, true, 5883)])
    (bcert := [(1126, false, 54), (1132, false, 54), (1133, false, 54), (1142, false, 54), (1158, false, 54), (1164, false, 54), (1190, false, 54), (1196, false, 54), (1254, false, 54), (1260, false, 54), (1261, false, 10), (1270, false, 54), (1382, false, 54), (1388, false, 54), (1414, false, 54), (1420, false, 54), (1446, false, 54), (1452, false, 54), (1636, false, 108), (1637, false, 108), (1638, false, 54), (1640, false, 108), (1641, false, 64), (1644, false, 54), (1652, false, 108), (1653, false, 64), (1656, false, 108), (1657, false, 64), (1668, false, 108), (1669, false, 44), (1670, false, 54), (1672, false, 44), (1676, false, 54), (1700, false, 108), (1702, false, 54), (1704, false, 64), (1708, false, 54), (1716, false, 64), (1720, false, 64), (1764, false, 108), (1765, false, 64), (1768, false, 108), (1769, false, 64), (1780, false, 108), (1781, false, 64), (1784, false, 108), (1785, false, 64), (1796, false, 44), (1800, false, 44), (1828, false, 64), (1832, false, 64), (1844, false, 64), (1848, false, 64), (1892, false, 108), (1893, false, 44), (1894, false, 54), (1896, false, 44), (1900, false, 54), (1908, false, 44), (1912, false, 44), (1924, false, 108), (1925, false, 44), (1926, false, 54), (1928, false, 44), (1932, false, 54), (1956, false, 108), (1958, false, 54), (1964, false, 54), (2020, false, 44), (2024, false, 44), (2036, false, 44), (2040, false, 44), (2052, false, 44), (2056, false, 44)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(776, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse1)
    (cert := [(54, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (168, false, 1), (172, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

