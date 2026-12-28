import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse1)
    (cert := [(0, true, 43), (2, true, 13), (5, true, 43), (7, true, 5), (9, true, 30), (11, true, 43), (12, true, 31), (13, true, 40), (14, true, 20), (15, true, 4), (16, true, 43), (17, true, 40), (18, true, 9), (19, true, 40), (20, true, 43), (21, true, 43), (22, true, 43), (23, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 20), (40, true, 20), (41, true, 3), (42, true, 3), (44, true, 20), (45, true, 20), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 20), (52, true, 3), (54, true, 40), (55, true, 40), (56, true, 111), (58, true, 3), (60, true, 3), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 3), (68, true, 20), (70, true, 20), (71, true, 3), (72, true, 3), (75, true, 20), (76, true, 20), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 20), (84, true, 3), (86, true, 20), (88, true, 20), (89, true, 1), (90, true, 2), (91, true, 3), (93, true, 20), (95, true, 20), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (102, true, 20), (103, true, 1), (104, true, 2), (106, true, 40), (107, true, 20), (108, true, 20), (111, true, 60), (112, true, 3), (113, true, 20), (115, true, 3), (117, true, 20), (118, true, 40), (122, true, 20), (123, true, 20), (125, true, 40), (126, true, 3), (127, true, 3), (128, true, 3), (129, true, 3), (130, true, 3), (131, true, 43), (132, true, 14), (133, true, 3), (135, true, 20), (136, true, 43), (137, true, 40), (138, true, 3), (171, true, 80), (172, false, 111)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(622, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse1)
    (cert := [(0, true, 38), (1, true, 2), (2, true, 18), (3, true, 17), (4, true, 34), (5, true, 165), (6, true, 2), (8, true, 34), (9, true, 18), (10, true, 12), (11, true, 38), (12, true, 34), (16, true, 38), (19, true, 34), (20, true, 38), (21, true, 38), (22, true, 38), (24, true, 4), (39, true, 17), (40, true, 17), (43, true, 17), (45, true, 17), (51, true, 17), (53, true, 34), (54, true, 34), (57, true, 129), (58, true, 4), (59, true, 129), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 4), (67, true, 4), (69, true, 17), (70, true, 17), (71, true, 4), (73, true, 4), (74, true, 17), (77, true, 17), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (83, true, 17), (85, true, 4), (86, true, 17), (87, true, 17), (89, true, 4), (92, true, 4), (94, true, 17), (96, true, 17), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 8), (102, true, 9), (105, true, 4), (107, true, 51), (109, true, 17), (110, true, 34), (111, true, 17), (112, true, 4), (114, true, 17), (116, true, 4), (117, true, 17), (119, true, 17), (120, true, 17), (121, true, 17), (123, true, 34), (124, true, 17), (126, true, 4), (127, true, 4), (128, true, 4), (129, true, 4), (130, true, 38), (131, true, 13), (134, true, 4), (135, true, 17), (136, true, 38), (137, true, 34), (139, true, 4), (140, true, 4), (141, true, 4), (142, true, 4), (143, true, 4), (144, true, 4), (145, true, 4), (146, true, 4), (147, true, 4), (148, true, 4), (149, true, 4), (150, true, 4), (151, true, 4), (152, true, 4), (153, true, 4), (154, true, 4), (155, true, 4), (156, true, 4), (157, true, 4), (158, true, 4), (159, true, 4), (160, true, 4), (161, true, 4), (162, true, 4), (163, true, 4), (164, true, 4), (165, true, 4), (166, true, 4), (167, true, 4), (168, true, 4), (169, true, 4), (170, true, 34), (171, true, 34), (172, true, 129), (173, false, 129)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1269, false, 4), (1272, false, 4), (1273, false, 4), (1284, false, 4), (1286, false, 4), (1292, false, 4), (1294, false, 4), (1316, false, 4), (1318, false, 4), (1320, false, 4), (1324, false, 4), (1326, false, 4), (1332, false, 4), (1336, false, 4), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1385, false, 4), (1388, false, 4), (1390, false, 4), (1396, false, 4), (1397, false, 4), (1400, false, 4), (1401, false, 4), (1412, false, 4), (1414, false, 4), (1420, false, 4), (1422, false, 4), (1444, false, 4), (1446, false, 4), (1448, false, 4), (1452, false, 4), (1454, false, 4), (1460, false, 4), (1464, false, 4), (1508, false, 4), (1509, false, 4), (1510, false, 4), (1512, false, 4), (1513, false, 4), (1516, false, 4), (1518, false, 4), (1524, false, 4), (1525, false, 4), (1528, false, 4), (1529, false, 4), (1540, false, 4), (1542, false, 4), (1548, false, 4), (1550, false, 4), (1572, false, 4), (1574, false, 4), (1576, false, 4), (1580, false, 4), (1582, false, 4), (1588, false, 4), (1592, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
