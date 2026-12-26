import ProofLab.Erdos1011SparseS10A5L9B2R471J85T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R471J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R471J85t2_sparse0)
    (cert := [(0, true, 45), (4, true, 30), (7, true, 40), (9, true, 16), (14, true, 30), (16, true, 15), (17, true, 27), (19, true, 30), (20, true, 45), (22, true, 14), (23, true, 20), (24, true, 159), (25, true, 35), (26, true, 30), (27, true, 40), (28, true, 154), (30, true, 15), (32, true, 5), (35, true, 18), (42, true, 15), (43, true, 5), (45, true, 15), (46, true, 5), (47, true, 15), (49, true, 10), (50, true, 5), (51, true, 119), (55, true, 15), (61, true, 15), (62, true, 12), (64, true, 6), (65, true, 9), (67, true, 6), (68, true, 14), (70, true, 4), (72, true, 12), (73, true, 6), (77, true, 25), (79, true, 20), (83, true, 18), (84, true, 18), (88, true, 18), (92, true, 18), (95, true, 30), (96, true, 6), (97, true, 12), (98, true, 15), (100, true, 15), (103, true, 5), (107, true, 40), (109, true, 5), (111, true, 15), (112, true, 5), (114, true, 15), (115, true, 5), (116, true, 6), (117, true, 10), (119, true, 24), (120, true, 5), (122, true, 5), (123, true, 5), (125, true, 3), (126, true, 12), (129, true, 45), (130, true, 40), (131, true, 40), (132, true, 30), (133, true, 10), (134, true, 5), (135, true, 5), (136, true, 5), (139, true, 5), (140, true, 5), (141, true, 5), (142, true, 5), (143, true, 5), (144, true, 5), (145, true, 5), (146, true, 5), (148, true, 5), (150, true, 5), (152, false, 119)])
    (bcert := [(1132, false, 5), (1133, false, 5), (1134, false, 5), (1156, false, 5), (1157, false, 5), (1158, false, 5), (1160, false, 5), (1161, false, 5), (1196, false, 5), (1260, false, 5), (1262, false, 5), (1284, false, 5), (1286, false, 5), (1388, false, 5), (1390, false, 5), (1412, false, 5), (1414, false, 5), (1636, false, 10), (1637, false, 10), (1638, false, 10), (1640, false, 10), (1641, false, 10), (1644, false, 5), (1645, false, 5), (1646, false, 5), (1652, false, 10), (1653, false, 10), (1654, false, 5), (1656, false, 10), (1657, false, 10), (1668, false, 5), (1669, false, 5), (1670, false, 5), (1672, false, 5), (1673, false, 5), (1700, false, 10), (1701, false, 5), (1702, false, 5), (1704, false, 5), (1705, false, 5), (1708, false, 5), (1716, false, 5), (1717, false, 5), (1720, false, 5), (1721, false, 5), (1764, false, 10), (1765, false, 5), (1766, false, 10), (1768, false, 5), (1769, false, 5), (1772, false, 5), (1774, false, 5), (1780, false, 5), (1781, false, 5), (1782, false, 5), (1784, false, 5), (1785, false, 5), (1796, false, 5), (1798, false, 5), (1892, false, 10), (1894, false, 10), (1900, false, 5), (1902, false, 5), (1924, false, 5), (1926, false, 5), (1956, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R471J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R471J85t2_sparse0)
    (cert := [(1, true, 6), (3, true, 4), (4, true, 4), (5, true, 2), (11, true, 2), (12, true, 6), (15, true, 2), (17, true, 6), (18, true, 4), (26, true, 6), (28, true, 6), (29, true, 12), (30, true, 1), (33, true, 6), (36, true, 6), (37, true, 6), (42, true, 1), (48, true, 1), (56, true, 114), (61, true, 1), (62, true, 18), (65, true, 1), (69, true, 12), (70, true, 6), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 2), (77, true, 5), (79, true, 6), (81, true, 18), (85, true, 12), (86, true, 6), (88, true, 18), (91, true, 6), (92, true, 6), (93, true, 6), (94, true, 36), (99, true, 1), (101, true, 1), (102, true, 6), (103, true, 1), (105, true, 6), (106, true, 2), (107, true, 4), (111, true, 1), (113, true, 1), (116, true, 6), (118, true, 4), (119, true, 4), (120, true, 5), (125, true, 1), (128, true, 8), (132, true, 6), (153, false, 114)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R471J85t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R471J85t2_sparse0)
    (cert := [(5, true, 8), (6, true, 16), (7, true, 23), (8, true, 11), (10, true, 24), (11, true, 24), (12, true, 24), (13, true, 13), (17, true, 13), (24, true, 24), (26, true, 24), (28, true, 24), (29, true, 16), (30, true, 11), (33, true, 24), (34, true, 16), (42, true, 11), (48, true, 11), (57, true, 24), (58, true, 192), (60, true, 1), (61, true, 10), (63, true, 40), (66, true, 11), (70, true, 24), (71, true, 16), (72, true, 16), (73, true, 24), (77, true, 3), (78, true, 24), (80, true, 24), (82, true, 40), (84, true, 8), (86, true, 24), (87, true, 8), (89, true, 24), (90, true, 16), (91, true, 40), (95, true, 80), (99, true, 11), (101, true, 11), (103, true, 13), (104, true, 12), (105, true, 24), (107, true, 2), (111, true, 11), (114, true, 11), (116, true, 24), (117, true, 12), (118, true, 13), (120, true, 2), (125, true, 11), (128, true, 9), (129, true, 24), (132, true, 8), (153, true, 24), (154, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l9_R471J85t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 73 21 0 471 85 2 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l9_R471J85t2_sparse0)
    (cert := [(0, true, 9480), (2, true, 1395), (4, true, 4572), (7, true, 10788), (9, true, 5880), (11, true, 3426), (12, true, 4734), (16, true, 2790), (17, true, 10178), (19, true, 2454), (20, true, 10788), (21, true, 1434), (23, true, 5841), (24, true, 10252), (27, true, 10788), (28, true, 8334), (30, true, 3513), (31, true, 536), (34, true, 1176), (38, true, 1308), (39, true, 1918), (40, true, 610), (41, true, 1918), (42, true, 3513), (44, true, 2990), (48, true, 3513), (49, true, 2454), (52, true, 7798), (53, true, 2354), (54, true, 636), (57, true, 5880), (59, true, 5880), (61, true, 3513), (64, true, 1176), (66, true, 3513), (68, true, 1176), (72, true, 159), (73, true, 3309), (77, true, 1470), (80, true, 7923), (83, true, 1176), (84, true, 3429), (86, true, 39), (89, true, 1176), (93, true, 1176), (96, true, 3528), (97, true, 3528), (99, true, 3513), (101, true, 3513), (104, true, 8496), (106, true, 573), (107, true, 324), (108, true, 2292), (110, true, 1146), (111, true, 3513), (114, true, 3513), (116, true, 5880), (118, true, 2367), (120, true, 1146), (121, true, 1146), (124, true, 573), (126, true, 30), (127, true, 2337), (129, true, 8870), (130, true, 7158), (131, true, 9642), (132, true, 5880), (133, true, 6054), (137, true, 2292), (138, true, 2292), (139, true, 2292), (144, true, 3600), (145, true, 2454), (146, true, 162), (147, true, 2292), (148, true, 536), (149, true, 610), (151, true, 1308), (152, true, 7798), (153, true, 5880), (154, true, 5880)])
    (bcert := [(1132, false, 2454), (1133, false, 2454), (1134, false, 2454), (1156, false, 3600), (1157, false, 3600), (1158, false, 3600), (1160, false, 3600), (1161, false, 2292), (1196, false, 2454), (1198, false, 2454), (1260, false, 2454), (1261, false, 2454), (1262, false, 2454), (1284, false, 3600), (1285, false, 3600), (1286, false, 3600), (1288, false, 3600), (1289, false, 2292), (1388, false, 2454), (1390, false, 2454), (1412, false, 3600), (1414, false, 3600), (1636, false, 6054), (1637, false, 6054), (1638, false, 6054), (1640, false, 6054), (1641, false, 4746), (1644, false, 2454), (1645, false, 162), (1646, false, 2454), (1652, false, 6054), (1653, false, 4136), (1654, false, 3762), (1656, false, 5444), (1657, false, 4136), (1668, false, 3600), (1669, false, 1308), (1670, false, 3600), (1672, false, 1308), (1700, false, 6054), (1701, false, 3600), (1702, false, 3762), (1704, false, 4908), (1705, false, 3600), (1708, false, 162), (1710, false, 162), (1716, false, 5518), (1717, false, 3600), (1718, false, 3226), (1720, false, 4908), (1721, false, 3600), (1764, false, 6054), (1765, false, 3762), (1766, false, 6054), (1768, false, 3762), (1769, false, 2454), (1772, false, 2454), (1773, false, 162), (1774, false, 2454), (1780, false, 3762), (1781, false, 1844), (1782, false, 3762), (1784, false, 3152), (1785, false, 1844), (1796, false, 3600), (1797, false, 1308), (1798, false, 3600), (1800, false, 1308), (1892, false, 6054), (1894, false, 6054), (1896, false, 4746), (1900, false, 2454), (1902, false, 2454), (1908, false, 5356), (1910, false, 3064), (1912, false, 4746), (1924, false, 3600), (1926, false, 3600), (1956, false, 5892), (1958, false, 3600), (1960, false, 4746), (1972, false, 5356), (1974, false, 3064), (1976, false, 4746)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

