import ProofLab.Erdos1011SparseS10A5L7KeyR501J149T2R501J149T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse2)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 2), (3, true, 10), (6, true, 1), (7, true, 10), (11, true, 5), (13, true, 4), (15, true, 5), (16, true, 5), (17, true, 6), (18, true, 10), (19, true, 10), (22, true, 10), (23, true, 10), (27, true, 10), (30, true, 5), (32, true, 5), (35, true, 4), (37, true, 5), (52, true, 4), (53, true, 5), (55, true, 5), (58, true, 5), (59, true, 5), (61, true, 5), (63, true, 5), (68, true, 5), (70, true, 10), (71, true, 5), (78, true, 4), (80, true, 4), (83, true, 4), (85, true, 2), (86, true, 2), (89, true, 4), (90, true, 4), (92, true, 8), (93, true, 6), (96, true, 10), (97, true, 10), (101, true, 5), (104, true, 5), (107, true, 10), (108, true, 5), (111, true, 2), (112, true, 3), (114, true, 9), (115, true, 4), (117, true, 10), (134, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse2)
    (cert := [(64, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (132, false, 1), (133, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse2)
    (cert := [(3, true, 5), (5, true, 5), (7, true, 12), (9, true, 2), (12, true, 2), (14, true, 1), (16, true, 12), (18, true, 4), (19, true, 10), (20, true, 2), (22, true, 12), (23, true, 2), (24, true, 10), (25, true, 12), (26, true, 10), (28, true, 8), (29, true, 6), (31, true, 6), (33, true, 7), (34, true, 3), (35, true, 10), (38, true, 6), (49, true, 96), (51, true, 20), (54, true, 6), (55, true, 6), (56, true, 10), (57, true, 4), (59, true, 12), (62, true, 6), (65, true, 12), (67, true, 6), (69, true, 2), (71, true, 6), (72, true, 6), (73, true, 12), (77, true, 20), (80, true, 12), (81, true, 8), (82, true, 4), (83, true, 12), (84, true, 4), (85, true, 20), (88, true, 12), (89, true, 8), (90, true, 12), (91, true, 8), (92, true, 40), (101, true, 6), (103, true, 6), (105, true, 6), (106, true, 8), (108, true, 12), (111, true, 6), (113, true, 4), (114, true, 9), (116, true, 12), (117, true, 2), (132, true, 12), (133, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R501J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 501 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R501J149t2_sparse2)
    (cert := [(0, true, 50), (3, true, 48), (4, true, 64), (7, true, 48), (8, true, 32), (10, true, 114), (15, true, 64), (16, true, 114), (19, true, 80), (21, true, 104), (22, true, 80), (23, true, 46), (25, true, 80), (26, true, 36), (29, true, 40), (31, true, 40), (35, true, 16), (36, true, 9), (38, true, 40), (39, true, 34), (40, true, 34), (41, true, 34), (42, true, 34), (43, true, 34), (44, true, 19), (45, true, 10), (46, true, 24), (47, true, 12), (48, true, 22), (50, true, 80), (52, true, 16), (54, true, 40), (55, true, 40), (58, true, 90), (60, true, 30), (62, true, 40), (65, true, 80), (66, true, 114), (67, true, 40), (70, true, 10), (71, true, 50), (72, true, 60), (79, true, 16), (80, true, 16), (83, true, 40), (87, true, 16), (88, true, 16), (90, true, 16), (94, true, 48), (95, true, 48), (98, true, 34), (99, true, 24), (100, true, 16), (102, true, 24), (104, true, 40), (106, true, 104), (108, true, 16), (109, true, 3), (110, true, 31), (111, true, 8), (112, true, 32), (114, true, 114), (115, true, 98), (116, true, 114), (117, true, 114), (118, true, 32), (119, true, 83), (120, true, 9), (121, true, 19), (122, true, 24), (123, true, 34), (124, true, 24), (125, true, 34), (126, true, 34), (127, true, 34), (128, true, 15), (129, true, 24), (130, true, 10), (132, true, 194), (133, true, 80)])
    (bcert := [(1126, false, 49), (1132, false, 49), (1133, false, 49), (1134, false, 15), (1142, false, 49), (1158, false, 49), (1164, false, 49), (1165, false, 39), (1166, false, 15), (1190, false, 49), (1196, false, 49), (1198, false, 15), (1206, false, 25), (1254, false, 49), (1260, false, 49), (1261, false, 49), (1262, false, 15), (1270, false, 49), (1286, false, 39), (1292, false, 39), (1293, false, 39), (1294, false, 5), (1318, false, 25), (1324, false, 25), (1334, false, 25), (1382, false, 49), (1388, false, 49), (1389, false, 39), (1390, false, 15), (1398, false, 39), (1414, false, 49), (1420, false, 49), (1421, false, 39), (1422, false, 15), (1446, false, 49), (1452, false, 49), (1454, false, 15), (1462, false, 15), (1510, false, 39), (1516, false, 39), (1517, false, 39), (1518, false, 5), (1526, false, 39), (1542, false, 39), (1548, false, 39), (1549, false, 39), (1550, false, 5), (1574, false, 15), (1580, false, 15), (1590, false, 15), (1636, false, 68), (1637, false, 68), (1638, false, 34), (1640, false, 68), (1641, false, 68), (1644, false, 34), (1645, false, 10), (1652, false, 68), (1653, false, 68), (1654, false, 10), (1656, false, 68), (1657, false, 68), (1668, false, 68), (1669, false, 34), (1670, false, 34), (1672, false, 34), (1673, false, 34), (1676, false, 34), (1700, false, 68), (1702, false, 34), (1704, false, 68), (1708, false, 34), (1716, false, 68), (1718, false, 10), (1720, false, 68), (1764, false, 68), (1765, false, 68), (1766, false, 10), (1768, false, 68), (1769, false, 68), (1772, false, 10), (1773, false, 10), (1780, false, 68), (1781, false, 68), (1782, false, 10), (1784, false, 68), (1785, false, 68), (1796, false, 34), (1797, false, 34), (1800, false, 34), (1801, false, 34), (1828, false, 68), (1830, false, 10), (1832, false, 68), (1836, false, 10), (1844, false, 68), (1846, false, 10), (1848, false, 68), (1892, false, 68), (1893, false, 34), (1894, false, 34), (1896, false, 34), (1897, false, 34), (1900, false, 34), (1908, false, 34), (1909, false, 34), (1912, false, 34), (1913, false, 34), (1924, false, 68), (1925, false, 34), (1926, false, 34), (1928, false, 34), (1929, false, 34), (1932, false, 34), (1956, false, 68), (1958, false, 34), (1960, false, 34), (1964, false, 34), (1972, false, 34), (1976, false, 34), (2020, false, 34), (2021, false, 34), (2024, false, 34), (2025, false, 34), (2036, false, 34), (2037, false, 34), (2040, false, 34), (2052, false, 34), (2053, false, 34), (2056, false, 34), (2084, false, 34), (2088, false, 34), (2100, false, 34)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

