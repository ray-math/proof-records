import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse113
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf226 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse113)
    (cert := [(0, true, 57), (1, true, 42), (2, true, 57), (3, true, 57), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 15), (8, true, 15), (9, true, 15), (10, true, 3), (11, true, 12), (12, true, 15), (13, true, 15), (14, true, 15), (15, true, 15), (16, true, 9), (17, true, 6), (18, true, 3), (19, true, 12), (20, true, 9), (21, true, 6), (22, true, 15), (23, true, 7), (24, true, 15), (25, true, 15), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 7), (30, true, 7), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 42), (36, true, 42), (37, true, 21), (38, true, 21), (39, true, 21), (40, true, 21), (42, true, 357), (46, true, 42), (48, true, 42), (49, true, 7), (50, true, 42), (51, true, 42), (52, true, 7), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 49), (57, true, 12), (58, true, 51), (59, true, 36), (60, true, 27), (61, true, 33), (62, true, 9), (63, true, 36), (64, true, 36), (65, true, 72), (66, true, 36), (67, true, 6), (68, true, 7), (69, true, 7), (70, true, 7), (71, true, 7), (72, true, 49), (73, true, 7), (74, true, 7), (75, true, 7), (76, true, 49), (77, true, 7), (78, true, 7), (79, true, 14), (80, true, 35), (81, true, 7), (82, true, 49), (83, true, 49), (84, true, 7), (85, true, 14), (86, true, 72), (87, true, 72), (88, true, 72), (89, true, 57), (90, true, 57), (91, true, 57), (92, true, 72), (93, true, 65), (94, true, 72), (95, true, 15), (96, true, 15), (97, true, 15), (98, true, 21), (101, true, 84), (102, false, 357), (103, true, 81), (104, true, 84), (105, true, 42)])
    (bcert := [(1380, false, 15), (1381, false, 15), (1382, false, 15), (1384, false, 15), (1388, false, 15), (1390, false, 15), (1396, false, 15), (1398, false, 15), (1400, false, 15), (1412, false, 15), (1413, false, 15), (1414, false, 15), (1444, false, 15), (1445, false, 15), (1446, false, 15), (1476, false, 15), (1477, false, 15), (1478, false, 15), (1508, false, 15), (1509, false, 15), (1510, false, 15), (1540, false, 15), (1541, false, 15), (1542, false, 15), (1572, false, 15), (1573, false, 15), (1574, false, 15), (1604, false, 15), (1605, false, 15), (1606, false, 15), (1636, false, 15), (1637, false, 15), (1638, false, 15), (1640, false, 15), (1644, false, 15), (1646, false, 15), (1652, false, 15), (1654, false, 15), (1656, false, 15), (1668, false, 15), (1669, false, 15), (1670, false, 15), (1700, false, 15), (1701, false, 15), (1702, false, 15), (1732, false, 15), (1733, false, 15), (1734, false, 15), (1764, false, 15), (1765, false, 15), (1766, false, 15), (1796, false, 15), (1797, false, 15), (1798, false, 15), (1828, false, 15), (1829, false, 15), (1830, false, 15), (1860, false, 15), (1861, false, 15), (1862, false, 15), (1892, false, 15), (1893, false, 15), (1894, false, 15), (1896, false, 15), (1900, false, 15), (1902, false, 15), (1908, false, 15), (1910, false, 15), (1912, false, 15), (1924, false, 15), (1925, false, 15), (1926, false, 15), (1956, false, 15), (1957, false, 15), (1958, false, 15), (1988, false, 15), (1989, false, 15), (1990, false, 15), (2020, false, 15), (2021, false, 15), (2022, false, 15), (2052, false, 15), (2053, false, 15), (2054, false, 15), (2084, false, 15), (2085, false, 15), (2086, false, 15), (2116, false, 15), (2117, false, 15), (2118, false, 15)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse113_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf227 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse113)
    (cert := [(4, true, 1), (41, true, 1), (43, true, 2), (44, true, 1), (45, true, 1), (47, true, 1), (98, true, 1), (99, false, 1), (100, false, 1), (101, true, 1), (102, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse113_subset r hr

end ProofLab.Erdos1011N41
