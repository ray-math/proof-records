import ProofLab.Erdos1011N41S9A5L5R255J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse0)
    (cert := [(0, true, 17), (3, true, 17), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 17), (9, true, 17), (11, true, 3), (12, true, 3), (14, true, 3), (15, true, 3), (18, true, 3), (19, true, 1), (20, true, 2), (22, true, 3), (23, true, 3), (26, true, 3), (27, true, 1), (28, true, 2), (30, true, 3), (31, true, 3), (34, true, 17), (35, true, 11), (36, true, 14), (39, true, 3), (41, true, 3), (46, true, 20), (48, true, 17), (52, true, 17), (55, true, 196), (74, true, 28), (77, true, 14), (81, true, 14), (92, true, 28), (95, true, 14), (99, true, 14), (102, true, 14), (103, true, 14), (105, true, 14), (111, true, 14), (113, true, 28), (114, true, 14), (115, true, 28), (116, true, 14), (117, true, 14), (118, true, 14), (120, true, 20), (121, true, 20), (122, true, 20), (123, true, 17), (125, true, 17), (126, true, 20), (127, true, 9), (128, true, 20), (129, true, 14), (133, true, 3), (141, true, 3), (142, true, 3), (144, false, 196), (145, false, 14)])
    (bcert := [(102, false, 14), (108, false, 14), (110, false, 11), (116, false, 14), (118, false, 11), (358, false, 22), (364, false, 25), (366, false, 56), (372, false, 25), (374, false, 56), (1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1398, false, 3), (1400, false, 3), (1412, false, 3), (1413, false, 3), (1414, false, 3), (1444, false, 3), (1445, false, 3), (1446, false, 3), (1476, false, 3), (1477, false, 3), (1478, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1540, false, 3), (1541, false, 3), (1542, false, 3), (1572, false, 3), (1573, false, 3), (1574, false, 3), (1604, false, 3), (1605, false, 3), (1606, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse0)
    (cert := [(0, true, 230), (1, true, 104), (2, true, 310), (3, true, 260), (7, true, 24), (10, true, 104), (11, true, 24), (12, true, 50), (13, true, 104), (14, true, 24), (15, true, 50), (16, true, 104), (17, true, 24), (19, true, 34), (20, true, 16), (21, true, 104), (22, true, 24), (23, true, 50), (24, true, 52), (25, true, 52), (26, true, 24), (28, true, 50), (29, true, 24), (31, true, 42), (32, true, 8), (33, true, 180), (37, true, 52), (38, true, 52), (40, true, 24), (42, true, 260), (43, true, 260), (44, true, 260), (45, true, 2685), (46, true, 180), (47, true, 93), (48, true, 180), (49, true, 13), (50, true, 50), (51, true, 130), (52, true, 180), (53, true, 180), (54, true, 39), (55, true, 505), (56, true, 93), (57, true, 93), (58, true, 13), (59, true, 117), (60, true, 13), (61, true, 39), (62, true, 39), (63, true, 39), (64, true, 93), (65, true, 93), (66, true, 13), (67, true, 117), (68, true, 13), (69, true, 39), (70, true, 39), (71, true, 39), (72, true, 93), (73, true, 273), (75, true, 13), (76, true, 117), (78, true, 13), (79, true, 39), (80, true, 39), (81, true, 39), (82, true, 93), (83, true, 93), (84, true, 13), (85, true, 117), (86, true, 13), (87, true, 39), (88, true, 39), (89, true, 39), (90, true, 93), (91, true, 273), (93, true, 13), (94, true, 117), (96, true, 13), (97, true, 39), (98, true, 39), (99, true, 39), (100, true, 93), (101, true, 273), (104, true, 13), (105, true, 117), (106, true, 13), (107, true, 39), (108, true, 26), (109, true, 13), (110, true, 39), (112, true, 273), (115, true, 180), (116, true, 13), (117, true, 39), (119, true, 90), (120, true, 50), (121, true, 230), (122, true, 230), (123, true, 334), (124, true, 334), (125, true, 334), (126, true, 334), (127, true, 334), (128, true, 334), (129, true, 156), (130, true, 39), (131, true, 13), (132, true, 93), (133, true, 11), (134, true, 11), (135, true, 11), (136, true, 11), (137, true, 11), (138, true, 11), (139, true, 11), (140, true, 11), (141, true, 11), (143, true, 11), (144, false, 505), (145, true, 780), (146, false, 2685), (147, false, 50), (148, false, 104)])
    (bcert := [(1380, false, 11), (1381, false, 11), (1382, false, 11), (1384, false, 11), (1388, false, 11), (1390, false, 11), (1396, false, 11), (1398, false, 11), (1412, false, 11), (1414, false, 11), (1416, false, 11), (1444, false, 11), (1446, false, 11), (1448, false, 11), (1476, false, 11), (1478, false, 11), (1480, false, 11), (1508, false, 11), (1510, false, 11), (1512, false, 11), (1540, false, 11), (1542, false, 11), (1544, false, 11), (1572, false, 11), (1574, false, 11), (1576, false, 11), (1604, false, 11), (1606, false, 11), (1608, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
