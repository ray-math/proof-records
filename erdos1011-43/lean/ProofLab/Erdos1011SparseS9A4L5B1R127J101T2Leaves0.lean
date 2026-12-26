import ProofLab.Erdos1011SparseS9A4L5B1R127J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse0)
    (cert := [(0, true, 1520), (2, true, 1696), (3, true, 728), (4, true, 176), (5, true, 1344), (6, true, 1168), (7, true, 1168), (8, true, 128), (9, true, 176), (11, true, 88), (12, true, 264), (13, true, 176), (15, true, 352), (16, true, 1091), (18, true, 176), (21, true, 352), (22, true, 648), (23, true, 648), (24, true, 648), (26, true, 1091), (27, true, 176), (29, true, 552), (33, true, 176), (37, true, 5506), (40, true, 1091), (41, true, 112), (42, true, 64), (43, true, 112), (44, true, 64), (47, true, 1091), (49, true, 1091), (50, true, 648), (51, true, 648), (52, true, 648), (53, true, 1091), (55, true, 176), (57, true, 176), (59, true, 860), (60, true, 77), (61, true, 154), (62, true, 176), (64, true, 176), (66, true, 1091), (67, true, 77), (68, true, 1014), (69, true, 872), (70, true, 872), (71, true, 200), (72, true, 1014), (73, true, 77), (75, true, 448), (77, true, 1496), (81, true, 424), (82, true, 872), (83, true, 1248), (84, true, 696), (86, true, 154), (87, true, 308), (88, true, 629), (91, true, 1091), (95, true, 1091), (99, true, 1091), (101, true, 1091), (103, true, 443), (104, true, 205), (106, true, 429), (107, true, 1520), (108, true, 1696), (109, true, 1696), (110, true, 1696), (111, true, 1168), (112, true, 176), (113, true, 176), (114, true, 176), (115, true, 176), (116, true, 176), (117, true, 176), (118, true, 176), (119, true, 176), (120, true, 176), (128, true, 176), (129, true, 176), (132, true, 176), (134, false, 1296), (136, false, 552), (138, false, 5506)])
    (bcert := [(1252, false, 176), (1253, false, 176), (1254, false, 176), (1256, false, 176), (1260, false, 176), (1262, false, 176), (1268, false, 176), (1270, false, 176), (1284, false, 176), (1288, false, 176), (1316, false, 176), (1320, false, 176), (1348, false, 176), (1352, false, 176), (1380, false, 176), (1381, false, 176), (1382, false, 176), (1384, false, 176), (1388, false, 176), (1390, false, 176), (1396, false, 176), (1398, false, 176), (1412, false, 176), (1416, false, 176), (1444, false, 176), (1448, false, 176), (1476, false, 176), (1480, false, 176), (1508, false, 176), (1509, false, 176), (1510, false, 176), (1512, false, 176), (1516, false, 176), (1518, false, 176), (1524, false, 176), (1526, false, 176), (1540, false, 176), (1544, false, 176), (1572, false, 176), (1576, false, 176), (1604, false, 176)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse0)
    (cert := [(0, true, 2450), (1, true, 70), (2, true, 2618), (3, true, 938), (4, true, 357), (5, true, 2093), (6, true, 1736), (7, true, 1736), (8, true, 147), (9, true, 238), (11, true, 84), (12, true, 511), (13, true, 238), (15, true, 595), (16, true, 969), (18, true, 238), (20, true, 49), (21, true, 546), (22, true, 1001), (23, true, 1001), (24, true, 1001), (26, true, 969), (27, true, 238), (29, true, 581), (33, true, 238), (38, true, 1855), (39, true, 969), (41, true, 238), (43, true, 238), (46, true, 969), (48, true, 969), (50, true, 1001), (51, true, 1001), (52, true, 1001), (53, true, 969), (55, true, 238), (57, true, 238), (60, true, 249), (61, true, 720), (62, true, 238), (63, true, 238), (66, true, 969), (67, true, 803), (68, true, 166), (69, true, 1330), (70, true, 1330), (71, true, 343), (72, true, 886), (74, true, 83), (75, true, 658), (77, true, 2345), (78, true, 119), (81, true, 672), (82, true, 1330), (83, true, 1792), (84, true, 1211), (87, true, 886), (89, true, 83), (90, true, 119), (91, true, 471), (92, true, 498), (93, true, 119), (94, true, 969), (96, true, 119), (97, true, 415), (98, true, 554), (100, true, 119), (102, true, 969), (104, true, 969), (105, true, 32), (106, true, 1481), (107, true, 2450), (108, true, 2450), (109, true, 2450), (110, true, 2688), (111, true, 1855), (112, true, 476), (113, true, 238), (114, true, 238), (115, true, 238), (116, true, 238), (117, true, 238), (118, true, 238), (119, true, 238), (120, true, 238), (121, true, 119), (122, true, 119), (123, true, 119), (124, true, 119), (125, true, 119), (126, true, 119), (127, true, 119), (128, true, 119), (129, true, 357), (130, true, 119), (131, true, 119), (132, true, 119), (134, false, 2002), (136, false, 581), (138, true, 1855)])
    (bcert := [(1252, false, 357), (1253, false, 357), (1254, false, 357), (1256, false, 357), (1257, false, 119), (1260, false, 357), (1262, false, 357), (1268, false, 357), (1270, false, 357), (1272, false, 119), (1284, false, 357), (1285, false, 119), (1288, false, 119), (1300, false, 119), (1316, false, 357), (1317, false, 119), (1320, false, 119), (1332, false, 119), (1348, false, 357), (1349, false, 119), (1352, false, 119), (1364, false, 119), (1380, false, 357), (1381, false, 357), (1382, false, 357), (1384, false, 357), (1385, false, 119), (1388, false, 357), (1390, false, 357), (1396, false, 357), (1398, false, 357), (1400, false, 119), (1412, false, 357), (1413, false, 119), (1416, false, 119), (1428, false, 119), (1444, false, 357), (1445, false, 119), (1448, false, 119), (1460, false, 119), (1476, false, 357), (1477, false, 119), (1480, false, 119), (1492, false, 119), (1508, false, 238), (1509, false, 238), (1510, false, 238), (1512, false, 238), (1516, false, 238), (1518, false, 238), (1524, false, 238), (1526, false, 238), (1540, false, 238), (1572, false, 238), (1604, false, 238)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse0)
    (cert := [(29, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (136, false, 1), (137, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(502, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse0)
    (cert := [(0, true, 92), (2, true, 104), (4, true, 18), (5, true, 74), (6, true, 28), (7, true, 56), (8, true, 4), (9, true, 8), (10, true, 4), (12, true, 30), (13, true, 12), (14, true, 16), (15, true, 14), (17, true, 31), (18, true, 12), (19, true, 28), (20, true, 2), (22, true, 33), (23, true, 33), (24, true, 33), (25, true, 31), (28, true, 12), (30, true, 46), (31, true, 47), (32, true, 62), (33, true, 12), (39, true, 31), (41, true, 12), (43, true, 12), (45, true, 31), (49, true, 31), (50, true, 33), (51, true, 33), (52, true, 33), (54, true, 31), (56, true, 12), (58, true, 12), (61, true, 31), (62, true, 12), (64, true, 12), (65, true, 31), (67, true, 31), (70, true, 47), (71, true, 52), (74, true, 31), (75, true, 53), (76, true, 46), (78, true, 6), (79, true, 53), (80, true, 6), (82, true, 7), (84, true, 47), (85, true, 52), (87, true, 31), (90, true, 6), (91, true, 31), (93, true, 6), (95, true, 31), (96, true, 6), (98, true, 31), (100, true, 6), (102, true, 31), (104, true, 31), (105, true, 2), (106, true, 92), (107, true, 92), (108, true, 92), (109, true, 92), (110, true, 73), (111, true, 62), (112, true, 24), (113, true, 12), (114, true, 12), (115, true, 12), (116, true, 12), (117, true, 12), (118, true, 12), (119, true, 12), (120, true, 12), (121, true, 6), (122, true, 6), (123, true, 6), (124, true, 6), (125, true, 6), (126, true, 6), (127, true, 6), (128, true, 6), (129, true, 18), (130, true, 6), (131, true, 6), (132, true, 6), (134, false, 66), (136, true, 155)])
    (bcert := [(1252, false, 18), (1253, false, 18), (1254, false, 18), (1256, false, 18), (1257, false, 6), (1260, false, 18), (1262, false, 18), (1268, false, 18), (1270, false, 18), (1272, false, 6), (1284, false, 18), (1285, false, 6), (1288, false, 6), (1300, false, 6), (1316, false, 18), (1317, false, 6), (1320, false, 6), (1332, false, 6), (1348, false, 18), (1349, false, 6), (1352, false, 6), (1364, false, 6), (1380, false, 18), (1381, false, 18), (1382, false, 18), (1384, false, 18), (1385, false, 6), (1388, false, 18), (1390, false, 18), (1396, false, 18), (1398, false, 18), (1400, false, 6), (1412, false, 18), (1413, false, 6), (1416, false, 6), (1428, false, 6), (1444, false, 18), (1445, false, 6), (1448, false, 6), (1460, false, 6), (1476, false, 18), (1477, false, 6), (1480, false, 6), (1492, false, 6), (1508, false, 12), (1509, false, 12), (1510, false, 12), (1512, false, 12), (1516, false, 12), (1518, false, 12), (1524, false, 12), (1526, false, 12), (1540, false, 12), (1572, false, 12), (1604, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

