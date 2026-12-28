import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse3)
    (cert := [(48, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (159, false, 1), (160, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 3 ++ [⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse3)
    (cert := [(0, true, 323), (1, true, 33), (2, true, 42), (3, true, 42), (4, true, 74), (5, true, 178), (6, true, 365), (7, true, 294), (8, true, 365), (9, true, 7), (10, true, 336), (11, true, 294), (12, true, 294), (13, true, 294), (14, true, 42), (15, true, 29), (16, true, 42), (17, true, 42), (18, true, 42), (19, true, 42), (20, true, 29), (21, true, 29), (22, true, 29), (23, true, 29), (24, true, 13), (25, true, 13), (26, true, 13), (27, true, 42), (28, true, 252), (29, true, 42), (30, true, 294), (31, true, 29), (32, true, 13), (33, true, 13), (34, true, 42), (35, true, 13), (36, true, 174), (37, true, 42), (38, true, 42), (39, true, 42), (40, true, 29), (41, true, 29), (42, true, 29), (43, true, 29), (44, true, 1239), (45, true, 13), (46, true, 13), (47, true, 13), (49, true, 187), (50, true, 336), (51, true, 42), (55, true, 42), (56, true, 252), (57, true, 294), (58, true, 29), (59, true, 13), (60, true, 13), (61, true, 42), (62, true, 13), (63, true, 174), (64, true, 42), (65, true, 42), (66, true, 42), (67, true, 29), (68, true, 29), (69, true, 29), (70, true, 29), (71, true, 161), (72, true, 294), (73, true, 13), (74, true, 42), (75, true, 42), (76, true, 210), (77, true, 13), (78, true, 174), (79, true, 294), (80, true, 42), (81, true, 81), (82, true, 323), (83, true, 29), (84, true, 155), (85, true, 294), (86, true, 294), (87, true, 291), (88, true, 3), (89, true, 29), (90, true, 161), (91, true, 13), (92, true, 174), (93, true, 42), (94, true, 174), (95, true, 161), (96, true, 468), (97, true, 42), (98, true, 42), (99, true, 42), (100, true, 29), (101, true, 119), (102, true, 42), (103, true, 29), (104, true, 29), (105, true, 133), (106, true, 28), (107, true, 29), (108, true, 42), (109, true, 294), (110, true, 14), (111, true, 105), (112, true, 14), (113, true, 133), (114, true, 281), (115, true, 290), (116, true, 365), (117, true, 358), (118, true, 294), (119, true, 13), (120, true, 29), (121, true, 29), (122, true, 29), (123, true, 29), (124, true, 29), (125, true, 29), (126, true, 29), (127, true, 29), (128, true, 29), (129, true, 29), (130, true, 29), (131, true, 29), (132, true, 29), (133, true, 29), (134, true, 29), (135, true, 29), (136, true, 29), (137, true, 29), (138, true, 29), (139, true, 29), (140, true, 29), (141, true, 29), (142, true, 29), (143, true, 29), (144, true, 29), (145, true, 29), (146, true, 29), (147, true, 29), (148, true, 29), (149, true, 29), (150, true, 29), (151, true, 29), (152, true, 29), (153, true, 29), (154, true, 29), (155, true, 29), (156, true, 29), (157, true, 29), (158, true, 29), (159, true, 523), (160, false, 161), (161, false, 1239)])
    (bcert := [(1380, false, 29), (1381, false, 29), (1382, false, 29), (1384, false, 29), (1388, false, 29), (1390, false, 29), (1396, false, 29), (1400, false, 29), (1412, false, 29), (1414, false, 29), (1420, false, 29), (1422, false, 29), (1508, false, 29), (1512, false, 29), (1524, false, 29), (1528, false, 29), (1636, false, 29), (1637, false, 29), (1638, false, 29), (1640, false, 29), (1644, false, 29), (1646, false, 29), (1652, false, 29), (1656, false, 29), (1668, false, 29), (1670, false, 29), (1676, false, 29), (1678, false, 29), (1764, false, 29), (1768, false, 29), (1780, false, 29), (1784, false, 29), (1892, false, 29), (1893, false, 29), (1894, false, 29), (1896, false, 29), (1900, false, 29), (1902, false, 29), (1908, false, 29), (1912, false, 29), (1924, false, 29), (1926, false, 29), (1932, false, 29), (1934, false, 29), (2020, false, 29), (2024, false, 29), (2036, false, 29), (2040, false, 29)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t3_sparse3_subset r hr


end ProofLab.Erdos1011N41
