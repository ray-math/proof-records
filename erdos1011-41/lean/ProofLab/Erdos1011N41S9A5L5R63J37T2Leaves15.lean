import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse15)
    (cert := [(0, true, 29), (3, true, 28), (4, true, 7), (9, true, 4), (10, true, 4), (11, true, 8), (12, true, 4), (13, true, 8), (15, true, 2), (17, true, 2), (19, true, 1), (20, true, 1), (22, true, 2), (24, true, 4), (26, true, 1), (27, true, 1), (28, true, 2), (29, true, 4), (30, true, 287), (31, true, 18), (32, true, 17), (33, true, 17), (34, true, 18), (36, true, 2), (38, true, 2), (40, true, 26), (41, true, 28), (42, true, 30), (43, true, 32), (44, true, 2), (46, true, 21), (47, true, 4), (49, true, 20), (50, true, 20), (51, true, 21), (52, true, 2), (55, true, 2), (58, true, 18), (59, true, 22), (61, true, 2), (62, true, 21), (64, true, 2), (65, true, 2), (66, true, 20), (67, true, 20), (68, true, 21), (69, true, 32), (70, true, 32), (71, true, 32), (72, true, 6), (74, true, 4), (75, true, 2), (77, true, 6), (80, true, 6), (84, true, 24), (85, true, 2), (86, true, 1), (87, true, 4), (89, true, 3), (90, true, 2), (91, true, 2), (93, true, 23), (95, true, 2), (96, true, 28), (97, true, 31), (98, true, 4), (99, true, 29), (100, true, 2), (101, true, 1), (102, true, 1), (103, true, 2), (104, true, 18), (105, true, 17), (106, true, 17), (107, true, 18), (108, true, 21), (109, true, 20), (110, true, 20), (111, true, 21), (112, true, 21), (113, true, 20), (114, true, 20), (115, true, 21), (116, true, 2), (117, true, 24), (118, true, 3), (119, true, 3), (120, true, 23), (121, true, 3), (122, true, 3), (123, true, 22), (124, true, 20), (125, true, 1), (126, true, 4), (127, true, 3), (128, true, 4), (130, false, 287), (131, true, 96), (132, true, 116), (133, true, 40)])
    (bcert := [(1188, false, 26), (1189, false, 26), (1190, false, 26), (1192, false, 26), (1193, false, 23), (1196, false, 26), (1197, false, 26), (1198, false, 26), (1204, false, 26), (1206, false, 26), (1208, false, 1), (1220, false, 26), (1221, false, 22), (1222, false, 22), (1224, false, 25), (1225, false, 22), (1228, false, 26), (1229, false, 22), (1230, false, 22), (1236, false, 2), (1238, false, 2), (1240, false, 1), (1252, false, 26), (1253, false, 26), (1254, false, 26), (1256, false, 26), (1257, false, 23), (1260, false, 26), (1261, false, 26), (1262, false, 26), (1268, false, 26), (1270, false, 26), (1272, false, 1), (1284, false, 26), (1285, false, 22), (1286, false, 22), (1288, false, 25), (1289, false, 22), (1292, false, 26), (1293, false, 22), (1294, false, 22), (1300, false, 2), (1302, false, 2), (1304, false, 1), (1316, false, 23), (1317, false, 23), (1318, false, 23), (1320, false, 23), (1321, false, 20), (1324, false, 23), (1325, false, 23), (1326, false, 23), (1332, false, 23), (1334, false, 23), (1348, false, 23), (1349, false, 19), (1350, false, 19), (1352, false, 22), (1353, false, 19), (1356, false, 23), (1357, false, 19), (1358, false, 19), (1380, false, 7), (1381, false, 7), (1382, false, 7), (1384, false, 7), (1385, false, 4), (1388, false, 7), (1389, false, 7), (1390, false, 7), (1396, false, 7), (1398, false, 7), (1412, false, 7), (1413, false, 3), (1414, false, 3), (1416, false, 6), (1417, false, 3), (1420, false, 7), (1421, false, 3), (1422, false, 3), (1444, false, 4), (1445, false, 4), (1446, false, 4), (1448, false, 4), (1449, false, 1), (1452, false, 4), (1453, false, 4), (1454, false, 4), (1460, false, 4), (1462, false, 4), (1476, false, 4), (1480, false, 3), (1484, false, 4), (1508, false, 4), (1509, false, 4), (1510, false, 4), (1512, false, 4), (1513, false, 1), (1516, false, 4), (1517, false, 4), (1518, false, 4), (1524, false, 4), (1526, false, 4), (1540, false, 4), (1544, false, 3), (1548, false, 4), (1572, false, 1), (1573, false, 1), (1574, false, 1), (1576, false, 1), (1580, false, 1), (1581, false, 1), (1582, false, 1), (1588, false, 1), (1590, false, 1), (1604, false, 1), (1612, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse15)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (14, true, 6), (15, true, 5), (16, true, 6), (17, true, 3), (18, true, 2), (19, true, 6), (20, true, 1), (21, true, 4), (23, true, 6), (25, true, 6), (29, true, 6), (35, true, 170), (37, true, 11), (39, true, 11), (45, true, 11), (48, true, 12), (52, true, 1), (53, true, 6), (54, true, 4), (55, true, 3), (56, true, 6), (57, true, 2), (60, true, 5), (61, true, 6), (63, true, 6), (64, true, 6), (73, true, 23), (76, true, 12), (78, true, 23), (79, true, 10), (81, true, 23), (82, true, 6), (83, true, 4), (88, true, 12), (92, true, 12), (94, true, 5), (95, true, 1), (97, true, 6), (98, true, 6), (128, true, 6), (131, false, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
