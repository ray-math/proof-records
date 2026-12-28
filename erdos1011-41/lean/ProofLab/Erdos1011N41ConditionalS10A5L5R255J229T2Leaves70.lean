import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse70
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf140 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse70)
    (cert := [(0, true, 13), (1, true, 10), (2, true, 6), (3, true, 3), (4, true, 2), (5, true, 2), (6, true, 13), (7, true, 10), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 2), (14, true, 1), (15, true, 3), (16, true, 3), (17, true, 1), (18, true, 2), (19, true, 3), (20, true, 3), (21, true, 1), (22, true, 2), (23, true, 10), (24, true, 3), (25, true, 3), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 10), (30, true, 10), (31, true, 66), (32, true, 50), (36, true, 10), (37, true, 10), (38, true, 8), (39, true, 126), (40, true, 126), (41, true, 10), (42, true, 10), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 11), (52, true, 4), (53, true, 8), (54, true, 7), (55, true, 5), (56, true, 5), (57, true, 7), (58, true, 8), (59, true, 9), (60, true, 1), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 5), (72, true, 16), (73, true, 82), (74, true, 82), (75, true, 13), (76, true, 53), (77, true, 63), (78, true, 16), (79, true, 16), (80, true, 132), (81, true, 10), (82, true, 3), (83, true, 3), (84, true, 3), (85, false, 66), (87, false, 50), (88, false, 10), (89, true, 280)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1414, false, 3), (1444, false, 3), (1445, false, 3), (1446, false, 3), (1476, false, 3), (1477, false, 3), (1478, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1540, false, 3), (1541, false, 3), (1542, false, 3), (1572, false, 3), (1573, false, 3), (1574, false, 3), (1604, false, 3), (1605, false, 3), (1606, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1644, false, 3), (1646, false, 3), (1652, false, 3), (1654, false, 3), (1656, false, 3), (1668, false, 3), (1669, false, 3), (1670, false, 3), (1700, false, 3), (1701, false, 3), (1702, false, 3), (1732, false, 3), (1733, false, 3), (1734, false, 3), (1764, false, 3), (1765, false, 3), (1766, false, 3), (1796, false, 3), (1797, false, 3), (1798, false, 3), (1828, false, 3), (1829, false, 3), (1830, false, 3), (1860, false, 3), (1861, false, 3), (1862, false, 3), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1900, false, 3), (1902, false, 3), (1908, false, 3), (1910, false, 3), (1912, false, 3), (1924, false, 3), (1925, false, 3), (1926, false, 3), (1956, false, 3), (1957, false, 3), (1958, false, 3), (1988, false, 3), (1989, false, 3), (1990, false, 3), (2020, false, 3), (2021, false, 3), (2022, false, 3), (2052, false, 3), (2053, false, 3), (2054, false, 3), (2084, false, 3), (2085, false, 3), (2086, false, 3), (2116, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse70_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf141 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(553, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse70)
    (cert := [(31, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (73, true, 1), (74, true, 1), (80, true, 1), (85, false, 1), (88, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse70_subset r hr

end ProofLab.Erdos1011N41
