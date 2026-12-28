import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse1)
    (cert := [(0, true, 60), (1, true, 503), (4, true, 36), (5, true, 6), (6, true, 55), (7, true, 36), (8, true, 36), (10, true, 60), (11, true, 36), (12, true, 60), (13, true, 36), (14, true, 60), (15, true, 30), (17, true, 24), (20, true, 24), (23, true, 12), (24, true, 12), (26, true, 22), (27, true, 22), (28, true, 8), (29, true, 22), (30, true, 8), (31, true, 5), (34, true, 60), (35, true, 483), (37, true, 22), (38, true, 467), (41, true, 22), (42, true, 8), (45, true, 24), (48, true, 24), (50, true, 5), (52, true, 24), (53, true, 38), (54, true, 20), (57, true, 82), (58, true, 24), (60, true, 68), (61, true, 38), (62, true, 14), (63, true, 6), (64, true, 44), (66, true, 5), (68, true, 24), (70, true, 24), (71, true, 24), (75, true, 5), (76, true, 24), (77, true, 12), (79, true, 12), (80, true, 24), (82, true, 5), (84, true, 5), (86, true, 21), (88, true, 20), (89, true, 24), (90, true, 24), (92, true, 24), (97, true, 4), (99, true, 5), (100, true, 9), (102, true, 60), (103, true, 60), (104, true, 60), (105, true, 60), (106, true, 36), (107, true, 24), (109, true, 24), (112, true, 24), (115, true, 24), (118, true, 24), (120, true, 24), (121, true, 24), (122, true, 24), (125, true, 24), (126, true, 24), (127, true, 24), (131, true, 24), (132, true, 24), (133, true, 24), (137, true, 24), (138, true, 24), (139, true, 24), (142, true, 24), (144, true, 24), (147, false, 499), (148, true, 60), (149, true, 461)])
    (bcert := [(1252, false, 24), (1253, false, 24), (1254, false, 24), (1256, false, 24), (1257, false, 24), (1260, false, 24), (1262, false, 24), (1268, false, 24), (1270, false, 24), (1272, false, 24), (1284, false, 24), (1285, false, 24), (1286, false, 24), (1288, false, 24), (1289, false, 24), (1300, false, 24), (1302, false, 24), (1304, false, 24), (1316, false, 24), (1317, false, 24), (1318, false, 24), (1320, false, 24), (1321, false, 24), (1332, false, 24), (1334, false, 24), (1336, false, 24), (1348, false, 24), (1349, false, 24), (1350, false, 24), (1352, false, 24), (1353, false, 24), (1364, false, 24), (1366, false, 24), (1368, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse1)
    (cert := [(0, true, 194), (1, true, 278), (2, true, 49), (3, true, 20), (4, true, 249), (7, true, 165), (8, true, 165), (9, true, 79), (10, true, 278), (11, true, 165), (12, true, 165), (13, true, 165), (14, true, 165), (15, true, 278), (16, true, 55), (18, true, 58), (19, true, 55), (21, true, 58), (22, true, 55), (25, true, 58), (26, true, 48), (27, true, 48), (29, true, 48), (31, true, 165), (32, true, 79), (33, true, 1992), (35, true, 48), (36, true, 26), (37, true, 48), (39, true, 14), (40, true, 110), (41, true, 48), (43, true, 26), (44, true, 26), (46, true, 26), (47, true, 26), (49, true, 270), (51, true, 26), (53, true, 201), (54, true, 91), (55, true, 55), (56, true, 201), (57, true, 91), (59, true, 96), (61, true, 146), (62, true, 146), (64, true, 96), (65, true, 26), (67, true, 299), (69, true, 55), (72, true, 29), (73, true, 26), (74, true, 299), (78, true, 55), (81, true, 29), (83, true, 270), (84, true, 86), (85, true, 158), (87, true, 543), (91, true, 103), (93, true, 29), (94, true, 7), (95, true, 6), (96, true, 35), (98, true, 48), (101, true, 74), (102, true, 223), (103, true, 223), (104, true, 249), (105, true, 249), (106, true, 165), (107, true, 113), (108, true, 26), (110, true, 26), (111, true, 26), (113, true, 26), (114, true, 26), (116, true, 26), (117, true, 26), (119, true, 55), (123, true, 26), (124, true, 55), (126, true, 55), (128, true, 29), (129, true, 26), (130, true, 55), (132, true, 55), (134, true, 29), (135, true, 26), (136, true, 55), (138, true, 55), (140, true, 29), (141, true, 29), (142, true, 55), (143, true, 29), (145, true, 29), (146, true, 55), (147, true, 124), (148, false, 1992)])
    (bcert := [(1252, false, 84), (1253, false, 84), (1254, false, 84), (1256, false, 84), (1260, false, 84), (1261, false, 55), (1262, false, 84), (1268, false, 84), (1270, false, 84), (1272, false, 84), (1284, false, 84), (1285, false, 29), (1286, false, 55), (1288, false, 55), (1292, false, 55), (1294, false, 55), (1300, false, 55), (1302, false, 26), (1304, false, 55), (1316, false, 84), (1317, false, 29), (1318, false, 55), (1320, false, 55), (1324, false, 55), (1326, false, 55), (1332, false, 55), (1334, false, 26), (1336, false, 55), (1348, false, 84), (1349, false, 29), (1350, false, 55), (1352, false, 55), (1356, false, 55), (1358, false, 55), (1364, false, 55), (1366, false, 26), (1368, false, 55), (1380, false, 58), (1381, false, 58), (1382, false, 58), (1384, false, 58), (1388, false, 58), (1389, false, 29), (1390, false, 58), (1396, false, 58), (1398, false, 58), (1400, false, 58), (1412, false, 58), (1413, false, 3), (1414, false, 29), (1416, false, 29), (1420, false, 29), (1422, false, 29), (1428, false, 29), (1432, false, 29), (1444, false, 58), (1445, false, 3), (1446, false, 29), (1448, false, 29), (1452, false, 29), (1454, false, 29), (1460, false, 29), (1464, false, 29), (1476, false, 58), (1477, false, 3), (1478, false, 29), (1480, false, 29), (1484, false, 29), (1486, false, 29), (1492, false, 29), (1496, false, 29), (1508, false, 29), (1509, false, 29), (1510, false, 29), (1512, false, 29), (1516, false, 29), (1518, false, 29), (1524, false, 29), (1526, false, 29), (1528, false, 29), (1540, false, 29), (1572, false, 29), (1604, false, 29)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
