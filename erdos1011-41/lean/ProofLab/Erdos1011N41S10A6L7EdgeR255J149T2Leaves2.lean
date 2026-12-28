import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse2)
    (cert := [(0, true, 112), (5, true, 84), (6, true, 112), (7, true, 91), (8, true, 112), (12, true, 84), (13, true, 91), (14, true, 84), (15, true, 42), (16, true, 84), (17, true, 14), (19, true, 84), (20, true, 84), (21, true, 98), (22, true, 21), (23, true, 7), (24, true, 21), (25, true, 21), (26, true, 21), (27, true, 14), (28, true, 7), (29, true, 7), (30, true, 7), (31, true, 7), (32, true, 7), (33, true, 42), (34, true, 42), (35, true, 42), (36, true, 42), (38, true, 30), (40, true, 42), (41, true, 42), (42, true, 7), (43, true, 154), (44, true, 70), (45, true, 1008), (46, true, 28), (47, true, 28), (48, true, 28), (49, true, 28), (50, true, 42), (51, true, 7), (52, true, 7), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 7), (58, true, 30), (59, true, 28), (60, true, 28), (61, true, 28), (62, true, 28), (63, true, 28), (64, true, 28), (65, true, 14), (66, true, 14), (67, true, 28), (68, true, 7), (69, true, 7), (70, true, 7), (71, true, 7), (73, true, 126), (74, true, 63), (75, true, 49), (76, true, 14), (77, true, 7), (78, true, 63), (79, true, 7), (80, true, 14), (81, true, 7), (83, true, 30), (85, true, 126), (86, true, 28), (87, true, 84), (88, true, 28), (89, true, 28), (90, true, 84), (91, true, 28), (92, true, 42), (93, true, 70), (94, true, 56), (95, true, 84), (96, true, 84), (97, true, 21), (98, true, 21), (99, true, 7), (100, true, 7), (102, true, 6), (103, true, 24), (104, true, 7), (105, true, 7), (106, true, 7), (108, true, 30), (109, true, 7), (110, true, 18), (112, true, 12), (113, true, 84), (115, true, 30), (116, true, 28), (117, true, 28), (118, true, 28), (119, true, 28), (120, true, 28), (121, true, 28), (122, true, 28), (123, true, 28), (124, true, 7), (125, true, 7), (126, true, 7), (127, true, 7), (128, true, 30), (129, true, 12), (131, true, 112), (132, true, 112), (133, true, 112), (134, true, 112), (135, true, 84), (136, true, 28), (137, true, 7), (138, true, 7), (139, true, 28), (140, true, 28), (141, true, 28), (142, true, 28), (143, true, 7), (144, true, 7), (145, true, 7), (146, true, 7), (147, true, 7), (148, true, 7), (149, true, 28), (150, true, 28), (151, true, 28), (152, true, 28), (153, true, 28), (154, true, 28), (155, true, 28), (156, true, 28), (157, true, 7), (158, true, 7), (159, true, 7), (160, true, 7), (161, true, 7), (162, true, 7), (163, true, 28), (164, true, 28), (165, true, 28), (166, true, 28), (167, true, 7), (168, true, 7), (169, true, 7), (170, true, 7), (171, true, 7), (172, true, 7), (173, true, 28), (174, true, 28), (175, true, 28), (176, true, 28), (177, true, 28), (178, true, 28), (179, true, 28), (180, true, 28), (181, true, 7), (182, true, 7), (183, true, 7), (184, true, 7), (185, true, 28), (186, true, 7), (187, true, 21), (189, true, 154), (190, false, 77), (191, false, 1050)])
    (bcert := [(1380, false, 28), (1381, false, 28), (1382, false, 28), (1384, false, 28), (1385, false, 28), (1388, false, 28), (1389, false, 21), (1390, false, 28), (1396, false, 28), (1397, false, 28), (1398, false, 21), (1400, false, 28), (1401, false, 28), (1412, false, 28), (1414, false, 28), (1420, false, 28), (1422, false, 28), (1444, false, 28), (1446, false, 28), (1448, false, 28), (1452, false, 28), (1454, false, 28), (1460, false, 28), (1462, false, 21), (1464, false, 28), (1508, false, 28), (1509, false, 28), (1510, false, 21), (1512, false, 28), (1513, false, 28), (1516, false, 21), (1517, false, 21), (1518, false, 21), (1524, false, 28), (1525, false, 28), (1526, false, 21), (1528, false, 28), (1529, false, 28), (1572, false, 28), (1574, false, 21), (1576, false, 28), (1580, false, 21), (1582, false, 21), (1588, false, 28), (1590, false, 21), (1592, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 ++ [⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse2)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (13, true, 1), (14, true, 1), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (37, true, 1), (38, true, 1), (39, true, 11), (43, true, 1), (57, true, 2), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (82, true, 2), (84, true, 1), (85, true, 1), (93, true, 1), (94, true, 1), (101, true, 2), (107, true, 2), (111, true, 1), (112, true, 1), (114, true, 4), (130, true, 1), (134, true, 1), (189, true, 1), (192, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse2_subset r hr


end ProofLab.Erdos1011N41
