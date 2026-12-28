import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse14)
    (cert := [(0, true, 6), (1, true, 18), (3, true, 12), (4, true, 18), (6, true, 18), (8, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (25, true, 18), (26, true, 18), (29, true, 18), (32, true, 6), (37, true, 18), (39, true, 6), (40, true, 4), (41, true, 8), (42, true, 12), (43, true, 18), (44, true, 18), (46, true, 6), (47, true, 12), (49, true, 54), (52, true, 18), (53, true, 18), (56, true, 6), (62, true, 16), (63, true, 2), (65, true, 14), (66, true, 20), (68, true, 2), (70, true, 6), (72, true, 18), (73, true, 14), (74, true, 2), (75, true, 20), (78, true, 2), (79, true, 20), (81, true, 18), (84, true, 36), (85, true, 18), (86, true, 6), (87, true, 6), (89, true, 6), (90, true, 6), (91, true, 18), (92, true, 6), (97, true, 3), (98, true, 6), (102, true, 18), (103, true, 18), (134, true, 18), (136, true, 36), (137, true, 12), (138, true, 18), (140, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse14)
    (cert := [(0, true, 146), (2, true, 80), (5, true, 146), (6, true, 114), (7, true, 66), (8, true, 130), (9, true, 146), (11, true, 130), (12, true, 146), (13, true, 130), (14, true, 530), (15, true, 146), (16, true, 16), (17, true, 32), (18, true, 16), (19, true, 32), (20, true, 32), (21, true, 32), (22, true, 32), (23, true, 16), (24, true, 16), (25, true, 57), (26, true, 57), (27, true, 16), (28, true, 57), (30, true, 20), (31, true, 12), (32, true, 38), (33, true, 16), (34, true, 16), (35, true, 16), (36, true, 32), (37, true, 114), (38, true, 16), (41, true, 57), (42, true, 76), (43, true, 114), (44, true, 114), (45, true, 375), (47, true, 57), (48, true, 16), (50, true, 89), (51, true, 16), (52, true, 41), (53, true, 114), (54, true, 64), (55, true, 32), (56, true, 38), (57, true, 400), (58, true, 16), (59, true, 16), (60, true, 16), (61, true, 32), (62, true, 57), (64, true, 16), (66, true, 130), (67, true, 9), (68, true, 16), (69, true, 16), (70, true, 38), (71, true, 57), (74, true, 16), (75, true, 155), (76, true, 14), (77, true, 2), (80, true, 57), (82, true, 98), (83, true, 73), (86, true, 38), (88, true, 70), (89, true, 38), (90, true, 38), (91, true, 114), (92, true, 38), (93, true, 16), (94, true, 16), (95, true, 16), (96, true, 32), (99, true, 38), (100, true, 19), (101, true, 130), (102, true, 114), (103, true, 114), (104, true, 130), (105, true, 114), (106, true, 16), (107, true, 32), (108, true, 32), (109, true, 16), (110, true, 16), (111, true, 32), (112, true, 16), (113, true, 16), (114, true, 16), (115, true, 32), (116, true, 16), (117, true, 16), (118, true, 32), (119, true, 16), (120, true, 16), (121, true, 16), (122, true, 32), (123, true, 16), (124, true, 16), (125, true, 32), (126, true, 16), (127, true, 16), (128, true, 16), (129, true, 32), (130, true, 16), (131, true, 16), (132, true, 16), (134, true, 114), (136, true, 603), (137, true, 76), (138, true, 178), (139, false, 400), (140, true, 89)])
    (bcert := [(1380, false, 16), (1381, false, 16), (1382, false, 16), (1384, false, 16), (1385, false, 16), (1396, false, 16), (1412, false, 16), (1414, false, 16), (1444, false, 16), (1446, false, 16), (1460, false, 16), (1508, false, 16), (1510, false, 16), (1524, false, 16), (1540, false, 16), (1542, false, 16), (1572, false, 16), (1574, false, 16), (1588, false, 16), (1636, false, 16), (1637, false, 16), (1638, false, 16), (1640, false, 16), (1641, false, 16), (1652, false, 16), (1668, false, 16), (1670, false, 16), (1700, false, 16), (1702, false, 16), (1716, false, 16), (1764, false, 16), (1766, false, 16), (1780, false, 16), (1796, false, 16), (1798, false, 16), (1828, false, 16), (1830, false, 16), (1844, false, 16), (1892, false, 16), (1893, false, 16), (1894, false, 16), (1896, false, 16), (1897, false, 16), (1908, false, 16), (1924, false, 16), (1926, false, 16), (1956, false, 16), (1958, false, 16), (1972, false, 16), (2020, false, 16), (2022, false, 16), (2036, false, 16), (2052, false, 16), (2054, false, 16), (2084, false, 16), (2086, false, 16), (2100, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse14_subset r hr


end ProofLab.Erdos1011N41
