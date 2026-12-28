import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse59

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf118 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse59)
    (cert := [(7, true, 1), (37, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (108, true, 1), (141, false, 1), (142, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse59_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf119 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse59)
    (cert := [(0, true, 242), (1, true, 242), (2, true, 410), (3, true, 22), (4, true, 244), (5, true, 132), (6, true, 242), (7, true, 198), (8, true, 44), (9, true, 88), (10, true, 42), (11, true, 44), (12, true, 44), (13, true, 22), (14, true, 22), (15, true, 88), (16, true, 44), (17, true, 22), (18, true, 66), (19, true, 77), (20, true, 42), (21, true, 44), (22, true, 77), (23, true, 77), (24, true, 44), (25, true, 42), (26, true, 42), (27, true, 42), (28, true, 42), (29, true, 196), (30, true, 44), (31, true, 22), (32, true, 22), (33, true, 44), (34, true, 44), (35, true, 212), (36, true, 44), (38, true, 154), (39, true, 410), (40, true, 410), (41, true, 366), (42, true, 44), (47, true, 154), (48, true, 1146), (49, true, 77), (50, true, 42), (51, true, 286), (52, true, 938), (53, true, 242), (54, true, 44), (55, true, 77), (56, true, 894), (57, true, 696), (58, true, 77), (59, true, 44), (60, true, 42), (61, true, 42), (62, true, 42), (63, true, 42), (64, true, 196), (65, true, 44), (66, true, 44), (67, true, 44), (68, true, 44), (69, true, 44), (70, true, 22), (71, true, 22), (72, true, 77), (73, true, 42), (74, true, 42), (75, true, 66), (76, true, 165), (77, true, 42), (78, true, 42), (79, true, 196), (80, true, 77), (81, true, 44), (82, true, 165), (83, true, 66), (84, true, 77), (85, true, 44), (86, true, 121), (87, true, 66), (88, true, 44), (89, true, 28), (90, true, 14), (91, true, 42), (92, true, 196), (93, true, 42), (94, true, 28), (95, true, 154), (96, true, 14), (97, true, 42), (98, true, 84), (99, true, 112), (100, true, 196), (101, true, 44), (102, true, 44), (103, true, 21), (104, true, 56), (105, true, 242), (106, true, 242), (107, true, 498), (108, true, 286), (109, true, 154), (110, true, 44), (111, true, 44), (112, true, 44), (113, true, 44), (114, true, 44), (115, true, 44), (116, true, 44), (117, true, 44), (118, true, 44), (119, true, 44), (120, true, 44), (121, true, 44), (122, true, 44), (123, true, 44), (124, true, 44), (125, true, 44), (126, true, 44), (127, true, 44), (128, true, 44), (129, true, 44), (130, true, 44), (131, true, 44), (132, true, 44), (133, true, 44), (134, true, 44), (135, true, 44), (136, false, 696), (137, true, 1466), (138, true, 894), (139, true, 154), (140, false, 212), (141, true, 1340), (142, false, 1146)])
    (bcert := [(1132, false, 44), (1133, false, 44), (1134, false, 44), (1164, false, 44), (1166, false, 44), (1196, false, 44), (1198, false, 44), (1260, false, 44), (1380, false, 44), (1381, false, 44), (1382, false, 44), (1384, false, 44), (1388, false, 44), (1389, false, 44), (1390, false, 44), (1396, false, 44), (1400, false, 44), (1412, false, 44), (1414, false, 44), (1420, false, 44), (1422, false, 44), (1444, false, 44), (1446, false, 44), (1452, false, 44), (1454, false, 44), (1508, false, 44), (1512, false, 44), (1516, false, 44), (1524, false, 44), (1528, false, 44), (1636, false, 44), (1637, false, 44), (1638, false, 44), (1640, false, 44), (1644, false, 44), (1645, false, 44), (1646, false, 44), (1652, false, 44), (1656, false, 44), (1668, false, 44), (1670, false, 44), (1676, false, 44), (1678, false, 44), (1700, false, 44), (1702, false, 44), (1708, false, 44), (1710, false, 44), (1764, false, 44), (1768, false, 44), (1772, false, 44), (1780, false, 44), (1784, false, 44), (1892, false, 44), (1893, false, 44), (1894, false, 44), (1896, false, 44), (1900, false, 44), (1901, false, 44), (1902, false, 44), (1908, false, 44), (1912, false, 44), (1924, false, 44), (1926, false, 44), (1932, false, 44), (1934, false, 44), (1956, false, 44), (1958, false, 44), (1964, false, 44), (1966, false, 44), (2020, false, 44), (2024, false, 44), (2028, false, 44), (2036, false, 44), (2040, false, 44)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse59_subset r hr


end ProofLab.Erdos1011N41
