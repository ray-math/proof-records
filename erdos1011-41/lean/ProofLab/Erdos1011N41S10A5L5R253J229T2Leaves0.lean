import ProofLab.Erdos1011N41S10A5L5R253J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse0)
    (cert := [(9, true, 10), (11, true, 10), (13, true, 10), (21, true, 2), (22, true, 8), (24, true, 40), (27, true, 10), (36, true, 10), (37, true, 12), (38, true, 2), (39, true, 4), (40, true, 12), (41, true, 12), (42, true, 2), (44, true, 10), (47, true, 20), (72, true, 5), (88, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(581, (1 : Int))], some (1 : Int), none⟩, ⟨[(582, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J229t2_sparse0)
    (cert := [(0, true, 286), (1, true, 78), (2, true, 390), (3, true, 104), (4, true, 208), (5, true, 286), (6, true, 182), (7, true, 182), (8, true, 182), (10, true, 168), (12, true, 182), (13, true, 182), (14, true, 168), (15, true, 14), (16, true, 28), (17, true, 126), (18, true, 168), (19, true, 168), (20, true, 1992), (23, true, 182), (25, true, 286), (26, true, 182), (28, true, 168), (29, true, 168), (30, true, 168), (31, true, 168), (32, true, 168), (33, true, 112), (34, true, 56), (35, true, 182), (38, true, 26), (40, true, 104), (42, true, 234), (43, true, 182), (45, true, 104), (46, true, 104), (48, true, 156), (49, true, 168), (50, true, 168), (51, true, 168), (52, true, 14), (53, true, 28), (54, true, 126), (55, true, 70), (56, true, 98), (57, true, 168), (58, true, 168), (59, true, 168), (60, true, 56), (61, true, 112), (62, true, 168), (63, true, 154), (64, true, 14), (65, true, 154), (66, true, 14), (67, true, 14), (68, true, 84), (69, true, 70), (70, true, 77), (71, true, 14), (73, true, 390), (74, true, 222), (75, true, 390), (76, true, 286), (77, true, 286), (78, true, 286), (79, true, 390), (80, true, 390), (81, true, 390), (82, true, 182), (83, true, 104), (84, true, 104), (85, true, 104), (86, false, 1992), (88, true, 286), (91, false, 168), (92, false, 168)])
    (bcert := [(1126, false, 104), (1134, false, 104), (1142, false, 104), (1158, false, 104), (1190, false, 104), (1222, false, 104), (1254, false, 104), (1286, false, 104), (1318, false, 104), (1350, false, 104), (1380, false, 104), (1381, false, 104), (1382, false, 104), (1384, false, 104), (1388, false, 104), (1390, false, 104), (1396, false, 104), (1398, false, 104), (1400, false, 104), (1412, false, 104), (1413, false, 104), (1414, false, 104), (1444, false, 104), (1445, false, 104), (1446, false, 104), (1476, false, 104), (1477, false, 104), (1478, false, 104), (1508, false, 104), (1509, false, 104), (1510, false, 104), (1540, false, 104), (1541, false, 104), (1542, false, 104), (1572, false, 104), (1573, false, 104), (1574, false, 104), (1604, false, 104), (1605, false, 104), (1606, false, 104), (1636, false, 104), (1637, false, 104), (1638, false, 104), (1640, false, 104), (1644, false, 104), (1646, false, 104), (1652, false, 104), (1654, false, 104), (1656, false, 104), (1668, false, 104), (1669, false, 104), (1670, false, 104), (1700, false, 104), (1701, false, 104), (1702, false, 104), (1732, false, 104), (1733, false, 104), (1734, false, 104), (1764, false, 104), (1765, false, 104), (1766, false, 104), (1796, false, 104), (1797, false, 104), (1798, false, 104), (1828, false, 104), (1829, false, 104), (1830, false, 104), (1860, false, 104), (1861, false, 104), (1862, false, 104), (1892, false, 104), (1893, false, 104), (1894, false, 104), (1896, false, 104), (1900, false, 104), (1902, false, 104), (1908, false, 104), (1910, false, 104), (1912, false, 104), (1924, false, 104), (1925, false, 104), (1926, false, 104), (1956, false, 104), (1957, false, 104), (1958, false, 104), (1988, false, 104), (1989, false, 104), (1990, false, 104), (2020, false, 104), (2021, false, 104), (2022, false, 104), (2052, false, 104), (2053, false, 104), (2054, false, 104), (2084, false, 104), (2085, false, 104), (2086, false, 104), (2116, false, 104)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
