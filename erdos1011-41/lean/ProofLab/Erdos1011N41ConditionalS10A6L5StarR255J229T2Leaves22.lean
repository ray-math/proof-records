import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Sparse22
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse22)
    (cert := [(0, true, 22), (2, true, 6), (3, true, 38), (5, true, 22), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 3), (10, true, 26), (11, true, 6), (12, true, 32), (13, true, 32), (14, true, 32), (15, true, 32), (16, true, 32), (17, true, 32), (18, true, 6), (19, true, 6), (20, true, 4), (21, true, 2), (22, true, 6), (23, true, 6), (24, true, 16), (25, true, 16), (26, true, 16), (27, true, 16), (28, true, 16), (29, true, 16), (30, true, 3), (31, true, 3), (32, true, 16), (34, true, 566), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 544), (42, true, 6), (43, true, 16), (44, true, 6), (45, true, 6), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 16), (50, true, 10), (51, true, 6), (52, true, 6), (53, true, 16), (54, true, 12), (55, true, 2), (56, true, 10), (57, true, 12), (58, true, 16), (59, true, 560), (60, true, 38), (61, true, 12), (62, true, 16), (63, true, 16), (64, true, 3), (65, true, 3), (66, true, 16), (67, true, 16), (68, true, 3), (69, true, 3), (70, true, 16), (71, true, 6), (72, true, 16), (73, true, 6), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 38), (78, true, 38), (79, true, 38), (80, true, 22), (81, true, 22), (82, true, 22), (83, true, 38), (84, true, 38), (85, true, 38), (86, true, 16), (87, true, 16), (88, true, 16), (89, true, 16), (90, true, 16), (91, true, 16), (92, true, 16), (93, true, 16), (94, true, 16), (95, true, 16), (96, true, 16), (97, true, 16), (98, true, 16), (99, true, 16), (100, true, 16), (101, true, 16), (102, true, 16), (103, true, 16), (104, true, 16), (105, true, 16), (106, true, 16), (107, true, 16), (108, true, 16), (109, false, 550), (112, true, 6), (113, true, 560), (114, true, 12), (115, true, 602)])
    (bcert := [(1380, false, 16), (1381, false, 16), (1382, false, 16), (1384, false, 16), (1388, false, 16), (1390, false, 16), (1396, false, 16), (1398, false, 16), (1400, false, 16), (1412, false, 16), (1413, false, 16), (1444, false, 16), (1445, false, 16), (1476, false, 16), (1477, false, 16), (1508, false, 16), (1509, false, 16), (1540, false, 16), (1541, false, 16), (1572, false, 16), (1573, false, 16), (1604, false, 16), (1605, false, 16), (1636, false, 16), (1637, false, 16), (1638, false, 16), (1640, false, 16), (1644, false, 16), (1646, false, 16), (1652, false, 16), (1654, false, 16), (1656, false, 16), (1668, false, 16), (1669, false, 16), (1700, false, 16), (1701, false, 16), (1732, false, 16), (1733, false, 16), (1764, false, 16), (1765, false, 16), (1796, false, 16), (1797, false, 16), (1828, false, 16), (1829, false, 16), (1860, false, 16), (1861, false, 16), (1892, false, 16), (1893, false, 16), (1894, false, 16), (1896, false, 16), (1900, false, 16), (1902, false, 16), (1908, false, 16), (1910, false, 16), (1912, false, 16), (1924, false, 16), (1925, false, 16), (1956, false, 16), (1957, false, 16), (1988, false, 16), (1989, false, 16), (2020, false, 16), (2021, false, 16), (2052, false, 16), (2053, false, 16), (2084, false, 16), (2085, false, 16), (2116, false, 16), (2117, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255E15Rows ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse22)
    (cert := [(1, true, 2), (4, true, 1), (33, true, 2), (37, true, 2), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 1), (109, false, 1), (110, true, 2), (111, true, 2), (113, false, 1), (114, false, 1), (115, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l5star_R255J229t2_sparse22_subset r hr

end ProofLab.Erdos1011N41
