import ProofLab.Erdos1011SparseS10A6L7EdgeKeyR255J149T2R255J149T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R255J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R255J149t2_sparse1)
    (cert := [(1, true, 7), (2, true, 7), (5, true, 7), (6, true, 7), (7, true, 7), (10, true, 7), (11, true, 7), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 7), (18, true, 21), (19, true, 7), (20, true, 7), (30, true, 2), (31, true, 3), (33, true, 14), (37, true, 7), (38, true, 14), (39, true, 14), (41, true, 5), (42, true, 7), (43, true, 7), (44, true, 7), (45, true, 7), (48, true, 5), (50, true, 7), (51, true, 7), (57, true, 7), (58, true, 7), (60, true, 2), (61, true, 3), (64, true, 5), (68, true, 3), (69, true, 2), (72, true, 15), (73, true, 4), (81, true, 5), (82, true, 2), (83, true, 7), (84, true, 7), (85, true, 7), (86, true, 7), (87, true, 7), (106, false, 14), (107, true, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l7edge_R255J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 73 19 1 255 149 2 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l7edge_R255J149t2_sparse1)
    (cert := [(0, true, 154), (1, true, 42), (3, true, 28), (4, true, 154), (8, true, 28), (9, true, 84), (10, true, 154), (11, true, 119), (14, true, 154), (15, true, 119), (17, true, 119), (18, true, 154), (19, true, 154), (20, true, 154), (21, true, 35), (22, true, 35), (23, true, 35), (24, true, 35), (25, true, 35), (26, true, 35), (27, true, 35), (28, true, 21), (29, true, 14), (32, true, 51), (34, true, 119), (35, true, 154), (36, true, 70), (40, true, 51), (42, true, 119), (43, true, 119), (44, true, 119), (45, true, 119), (46, true, 35), (47, true, 35), (49, true, 51), (50, true, 119), (51, true, 119), (52, true, 35), (53, true, 35), (54, true, 21), (55, true, 14), (56, true, 35), (57, true, 84), (58, true, 154), (59, true, 35), (61, true, 51), (62, true, 21), (63, true, 14), (65, true, 34), (66, true, 17), (67, true, 35), (69, true, 51), (70, true, 119), (71, true, 119), (73, true, 17), (74, true, 34), (75, true, 21), (76, true, 14), (77, true, 35), (78, true, 35), (79, true, 35), (80, true, 35), (81, true, 51), (82, true, 68), (83, true, 126), (84, true, 119), (85, true, 119), (86, true, 119), (87, true, 119), (88, true, 70), (89, true, 35), (90, true, 35), (91, true, 35), (92, true, 35), (93, true, 35), (94, true, 35), (95, true, 35), (96, true, 35), (97, true, 35), (98, true, 35), (99, true, 35), (100, true, 35), (101, true, 35), (102, true, 35), (103, true, 35), (104, true, 35), (105, true, 35), (106, true, 343)])
    (bcert := [(1380, false, 35), (1381, false, 35), (1382, false, 35), (1384, false, 35), (1385, false, 35), (1388, false, 35), (1390, false, 35), (1396, false, 35), (1397, false, 35), (1400, false, 35), (1401, false, 35), (1412, false, 35), (1414, false, 35), (1420, false, 35), (1422, false, 35), (1444, false, 35), (1446, false, 35), (1448, false, 35), (1452, false, 35), (1454, false, 35), (1460, false, 35), (1464, false, 35), (1508, false, 35), (1509, false, 35), (1510, false, 35), (1512, false, 35), (1513, false, 35), (1516, false, 35), (1518, false, 35), (1524, false, 35), (1525, false, 35), (1528, false, 35), (1529, false, 35), (1540, false, 35), (1542, false, 35), (1548, false, 35), (1550, false, 35), (1572, false, 35), (1574, false, 35), (1576, false, 35), (1580, false, 35), (1582, false, 35), (1588, false, 35), (1592, false, 35), (1636, false, 35), (1637, false, 35), (1638, false, 35), (1640, false, 35), (1641, false, 35), (1644, false, 35), (1646, false, 35), (1652, false, 35), (1653, false, 35), (1656, false, 35), (1657, false, 35), (1668, false, 35), (1670, false, 35), (1676, false, 35), (1678, false, 35), (1700, false, 35), (1702, false, 35), (1704, false, 35), (1708, false, 35), (1710, false, 35), (1716, false, 35), (1720, false, 35), (1764, false, 35), (1765, false, 35), (1766, false, 35), (1768, false, 35), (1769, false, 35), (1772, false, 35), (1774, false, 35), (1780, false, 35), (1781, false, 35), (1784, false, 35), (1785, false, 35), (1796, false, 35), (1798, false, 35), (1804, false, 35), (1806, false, 35), (1828, false, 35), (1830, false, 35), (1832, false, 35), (1836, false, 35), (1838, false, 35), (1844, false, 35), (1848, false, 35)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l7edge_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

