import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse42

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse42)
    (cert := [(0, true, 74), (1, true, 18), (4, true, 64), (6, true, 10), (7, true, 56), (8, true, 82), (9, true, 8), (10, true, 66), (11, true, 82), (12, true, 8), (13, true, 74), (14, true, 66), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 2), (25, true, 6), (26, true, 8), (27, true, 8), (29, true, 8), (30, true, 58), (32, true, 66), (33, true, 66), (35, true, 8), (36, true, 8), (38, true, 66), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 66), (44, true, 66), (46, true, 66), (48, true, 66), (50, true, 74), (51, true, 74), (52, true, 308), (53, true, 242), (56, true, 8), (57, true, 8), (59, true, 66), (60, true, 8), (61, true, 8), (62, true, 4), (63, true, 4), (64, true, 8), (66, true, 66), (68, true, 24), (69, true, 26), (70, true, 82), (71, true, 66), (73, true, 16), (74, true, 50), (76, true, 132), (78, true, 34), (79, true, 32), (82, true, 66), (83, true, 132), (85, true, 66), (87, true, 66), (89, true, 50), (90, true, 24), (91, true, 8), (92, true, 66), (94, true, 66), (96, true, 8), (97, true, 33), (98, true, 74), (99, true, 74), (100, true, 82), (101, true, 82), (102, true, 66), (103, true, 8), (104, true, 8), (105, true, 8), (106, true, 8), (107, true, 8), (108, true, 8), (109, true, 8), (110, true, 8), (111, true, 8), (112, true, 8), (113, true, 8), (114, true, 8), (115, true, 8), (116, true, 8), (117, true, 8), (118, true, 8), (119, true, 8), (120, true, 8), (121, true, 8), (122, true, 8), (123, true, 8), (124, true, 8), (125, true, 8), (126, true, 8), (127, true, 8), (129, true, 456), (130, false, 308), (131, true, 66), (132, true, 66)])
    (bcert := [(1380, false, 8), (1381, false, 8), (1382, false, 8), (1384, false, 8), (1396, false, 8), (1400, false, 8), (1412, false, 8), (1413, false, 8), (1414, false, 8), (1416, false, 8), (1444, false, 8), (1446, false, 8), (1508, false, 8), (1512, false, 8), (1524, false, 8), (1528, false, 8), (1540, false, 8), (1544, false, 8), (1636, false, 8), (1637, false, 8), (1638, false, 8), (1640, false, 8), (1652, false, 8), (1656, false, 8), (1668, false, 8), (1669, false, 8), (1670, false, 8), (1672, false, 8), (1700, false, 8), (1702, false, 8), (1764, false, 8), (1768, false, 8), (1780, false, 8), (1784, false, 8), (1796, false, 8), (1800, false, 8), (1892, false, 8), (1893, false, 8), (1894, false, 8), (1896, false, 8), (1908, false, 8), (1912, false, 8), (1924, false, 8), (1925, false, 8), (1926, false, 8), (1928, false, 8), (1956, false, 8), (1958, false, 8), (2020, false, 8), (2024, false, 8), (2036, false, 8), (2040, false, 8), (2052, false, 8), (2056, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse42_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse42)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (28, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (33, true, 1), (34, true, 3), (37, true, 2), (38, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (54, true, 1), (55, true, 3), (58, true, 2), (59, true, 2), (65, true, 57), (67, true, 4), (70, true, 8), (72, true, 4), (75, true, 4), (77, true, 8), (80, true, 4), (81, true, 1), (84, true, 8), (86, true, 4), (88, true, 4), (89, true, 2), (90, true, 2), (93, true, 4), (95, true, 4), (97, true, 2), (99, true, 2), (101, true, 2), (102, true, 2), (129, true, 2), (131, false, 5), (132, false, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse42_subset r hr


end ProofLab.Erdos1011N41
