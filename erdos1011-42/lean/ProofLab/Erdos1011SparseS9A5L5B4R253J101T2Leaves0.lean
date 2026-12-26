import ProofLab.Erdos1011SparseS9A5L5B4R253J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 253 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 253 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R253J101t2_sparse0)
    (cert := [(3, true, 20), (5, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (14, true, 20), (15, true, 30), (22, true, 20), (24, true, 20), (25, true, 10), (56, true, 230), (59, true, 20), (60, true, 10), (61, true, 20), (63, true, 22), (64, true, 6), (65, true, 22), (67, true, 50), (76, true, 50), (80, true, 50), (83, true, 20), (84, true, 20), (85, true, 10), (86, true, 20), (87, true, 20), (88, true, 10), (89, true, 100), (97, true, 22), (98, true, 6), (99, true, 22), (101, true, 2), (102, true, 2), (122, true, 25), (127, true, 10), (129, true, 20), (168, false, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R253J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 253 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 253 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R253J101t2_sparse0)
    (cert := [(0, true, 1177), (1, true, 488), (3, true, 473), (4, true, 327), (6, true, 752), (8, true, 855), (11, true, 855), (12, true, 850), (14, true, 5), (16, true, 425), (17, true, 425), (18, true, 5), (20, true, 5), (23, true, 341), (26, true, 5), (28, true, 425), (29, true, 5), (30, true, 5), (31, true, 322), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 10), (36, true, 322), (38, true, 206), (39, true, 116), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 10), (44, true, 322), (47, true, 322), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 10), (52, true, 322), (55, true, 322), (57, true, 850), (58, true, 425), (60, true, 518), (61, true, 757), (62, true, 425), (63, true, 430), (64, true, 415), (65, true, 430), (68, true, 341), (69, true, 5), (73, true, 5), (74, true, 322), (77, true, 341), (78, true, 5), (79, true, 322), (81, true, 341), (84, true, 341), (88, true, 341), (90, true, 509), (91, true, 514), (92, true, 168), (93, true, 5), (94, true, 276), (95, true, 46), (96, true, 425), (97, true, 269), (98, true, 249), (99, true, 757), (100, true, 850), (102, true, 850), (105, true, 5), (108, true, 242), (109, true, 80), (112, true, 5), (115, true, 126), (116, true, 196), (120, true, 341), (121, true, 84), (125, true, 836), (126, true, 1177), (127, true, 1182), (128, true, 1182), (129, true, 1182), (130, true, 377), (131, true, 644), (139, true, 5), (140, true, 322), (142, true, 5), (143, true, 322), (145, true, 5), (146, true, 322), (149, true, 5), (151, true, 322), (154, true, 5), (156, true, 322), (160, true, 322), (161, true, 322), (162, true, 322), (164, true, 5), (166, true, 5), (167, false, 5), (168, true, 850)])
    (bcert := [(1126, false, 322), (1134, false, 322), (1142, false, 322), (1158, false, 322), (1166, false, 317), (1190, false, 322), (1198, false, 317), (1222, false, 322), (1230, false, 317), (1254, false, 322), (1262, false, 322), (1270, false, 322), (1286, false, 322), (1294, false, 317), (1318, false, 322), (1326, false, 317), (1350, false, 322), (1358, false, 317), (1380, false, 322), (1381, false, 322), (1384, false, 322), (1385, false, 317), (1388, false, 322), (1389, false, 317), (1396, false, 322), (1412, false, 322), (1413, false, 317), (1416, false, 322), (1417, false, 317), (1420, false, 317), (1421, false, 312), (1444, false, 322), (1445, false, 317), (1448, false, 322), (1449, false, 317), (1452, false, 317), (1453, false, 312), (1476, false, 322), (1477, false, 317), (1480, false, 322), (1481, false, 317), (1484, false, 317), (1485, false, 312), (1508, false, 322), (1509, false, 322), (1512, false, 322), (1513, false, 317), (1516, false, 322), (1517, false, 317), (1524, false, 322), (1540, false, 322), (1541, false, 317), (1544, false, 322), (1545, false, 317), (1548, false, 317), (1549, false, 312), (1572, false, 322), (1573, false, 317), (1576, false, 322), (1577, false, 317), (1580, false, 317), (1581, false, 312), (1604, false, 322), (1605, false, 317), (1608, false, 322), (1612, false, 317)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 253 101 2 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 253 101 2 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R253J101t2_sparse0)
    (cert := [(0, true, 1454), (1, true, 3756), (2, true, 3756), (4, true, 3294), (6, true, 6342), (7, true, 3076), (8, true, 7050), (10, true, 1660), (12, true, 7050), (13, true, 3974), (16, true, 1538), (17, true, 1538), (19, true, 680), (21, true, 680), (22, true, 2820), (27, true, 680), (28, true, 1538), (31, true, 980), (36, true, 980), (37, true, 830), (38, true, 980), (44, true, 980), (45, true, 830), (46, true, 980), (53, true, 980), (54, true, 830), (55, true, 980), (58, true, 1538), (60, true, 7690), (61, true, 898), (62, true, 1538), (63, true, 2586), (65, true, 6002), (66, true, 340), (68, true, 2820), (70, true, 7050), (71, true, 5104), (72, true, 7050), (73, true, 490), (74, true, 830), (75, true, 340), (76, true, 2820), (78, true, 490), (79, true, 830), (82, true, 2820), (84, true, 3160), (86, true, 2820), (89, true, 4230), (90, true, 1410), (92, true, 4230), (93, true, 490), (94, true, 450), (95, true, 380), (96, true, 1538), (97, true, 2586), (99, true, 6002), (100, true, 3076), (102, true, 3076), (103, true, 490), (104, true, 490), (106, true, 490), (107, true, 490), (108, true, 694), (109, true, 286), (110, true, 490), (111, true, 490), (113, true, 490), (114, true, 490), (116, true, 980), (117, true, 490), (118, true, 490), (119, true, 490), (120, true, 1538), (123, true, 1282), (124, true, 705), (125, true, 8030), (126, true, 8030), (127, true, 8030), (128, true, 8030), (129, true, 8030), (130, true, 7050), (131, true, 640), (132, true, 680), (133, true, 680), (134, true, 680), (135, true, 830), (136, true, 830), (137, true, 830), (138, true, 340), (139, true, 490), (140, true, 830), (141, true, 340), (142, true, 490), (143, true, 830), (144, true, 340), (145, true, 490), (146, true, 830), (147, true, 490), (148, true, 490), (149, true, 490), (150, true, 490), (151, true, 980), (152, true, 490), (153, true, 490), (154, true, 490), (155, true, 490), (156, true, 980), (157, true, 490), (158, true, 490), (159, true, 490), (160, true, 490), (161, true, 150), (162, true, 490), (163, true, 340), (165, true, 150), (167, true, 19204)])
    (bcert := [(1126, false, 150), (1134, false, 150), (1142, false, 150), (1158, false, 150), (1190, false, 150), (1222, false, 150), (1254, false, 150), (1262, false, 150), (1270, false, 150), (1380, false, 490), (1381, false, 490), (1384, false, 490), (1385, false, 490), (1388, false, 490), (1396, false, 490), (1412, false, 490), (1413, false, 490), (1416, false, 490), (1417, false, 490), (1444, false, 490), (1445, false, 490), (1448, false, 490), (1449, false, 490), (1476, false, 490), (1477, false, 490), (1480, false, 490), (1481, false, 490), (1508, false, 490), (1516, false, 490), (1524, false, 490)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

