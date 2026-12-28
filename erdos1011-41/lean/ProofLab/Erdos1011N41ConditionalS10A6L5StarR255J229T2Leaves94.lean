import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse94
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf188 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse94)
    (cert := [(34, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (74, true, 1), (76, false, 1), (82, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse94_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf189 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse94)
    (cert := [(0, true, 13), (1, true, 10), (2, true, 13), (3, true, 13), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 1), (19, true, 2), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 1), (24, true, 2), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 10), (29, true, 20), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 13), (34, true, 1), (35, true, 40), (39, true, 2), (40, true, 10), (41, true, 12), (42, true, 10), (43, true, 1), (44, true, 4), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 6), (49, true, 8), (50, true, 7), (51, true, 7), (52, true, 3), (53, true, 8), (54, true, 7), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 5), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 13), (66, true, 13), (67, true, 13), (68, true, 16), (69, true, 16), (70, true, 16), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 14), (77, false, 2), (78, true, 22), (79, false, 20), (81, true, 26), (82, false, 40)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1414, false, 3), (1444, false, 3), (1445, false, 3), (1446, false, 3), (1476, false, 3), (1477, false, 3), (1478, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1540, false, 3), (1541, false, 3), (1542, false, 3), (1572, false, 3), (1573, false, 3), (1574, false, 3), (1604, false, 3), (1605, false, 3), (1606, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1644, false, 3), (1646, false, 3), (1652, false, 3), (1654, false, 3), (1656, false, 3), (1668, false, 3), (1669, false, 3), (1670, false, 3), (1700, false, 3), (1701, false, 3), (1702, false, 3), (1732, false, 3), (1733, false, 3), (1734, false, 3), (1764, false, 3), (1765, false, 3), (1766, false, 3), (1796, false, 3), (1797, false, 3), (1798, false, 3), (1828, false, 3), (1829, false, 3), (1830, false, 3), (1860, false, 3), (1861, false, 3), (1862, false, 3), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1900, false, 3), (1902, false, 3), (1908, false, 3), (1910, false, 3), (1912, false, 3), (1924, false, 3), (1925, false, 3), (1926, false, 3), (1956, false, 3), (1957, false, 3), (1958, false, 3), (1988, false, 3), (1989, false, 3), (1990, false, 3), (2020, false, 3), (2021, false, 3), (2022, false, 3), (2052, false, 3), (2053, false, 3), (2054, false, 3), (2084, false, 3), (2085, false, 3), (2086, false, 3), (2116, false, 3), (2117, false, 3), (2118, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse94_subset r hr

end ProofLab.Erdos1011N41
