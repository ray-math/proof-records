import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse8)
    (cert := [(0, true, 36), (1, true, 2), (2, true, 2), (3, true, 34), (4, true, 59), (5, true, 4), (6, true, 36), (7, true, 32), (8, true, 36), (9, true, 36), (16, true, 4), (18, true, 4), (19, true, 9), (20, true, 4), (22, true, 9), (23, true, 9), (25, true, 4), (27, true, 4), (28, true, 32), (30, true, 8), (31, true, 148), (33, true, 36), (34, true, 4), (35, true, 97), (36, true, 9), (37, true, 4), (38, true, 9), (39, true, 97), (40, true, 88), (41, true, 88), (42, true, 97), (43, true, 9), (44, true, 4), (46, true, 4), (47, true, 40), (48, true, 9), (49, true, 4), (50, true, 9), (51, true, 9), (52, true, 4), (54, true, 4), (55, true, 40), (56, true, 4), (57, true, 45), (59, true, 36), (60, true, 36), (61, true, 36), (62, true, 97), (63, true, 97), (64, true, 40), (65, true, 45), (67, true, 61), (77, true, 18), (78, true, 27), (81, true, 4), (83, true, 40), (85, true, 8), (86, true, 32), (92, true, 9), (94, true, 4), (95, true, 5), (96, true, 36), (97, true, 32), (98, true, 36), (111, false, 148), (112, false, 61), (115, true, 36), (116, true, 97), (118, true, 370), (119, true, 298)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse8)
    (cert := [(0, true, 11), (4, true, 29), (8, true, 22), (9, true, 1), (10, true, 4), (11, true, 3), (12, true, 4), (13, true, 4), (14, true, 10), (15, true, 2), (17, true, 2), (21, true, 2), (24, true, 2), (26, true, 2), (28, true, 4), (29, true, 2), (31, true, 57), (32, true, 26), (34, true, 2), (37, true, 2), (44, true, 2), (45, true, 2), (47, true, 6), (49, true, 2), (52, true, 2), (53, true, 2), (55, true, 6), (56, true, 2), (58, true, 4), (61, true, 2), (64, true, 24), (66, true, 4), (68, true, 29), (69, true, 29), (70, true, 29), (71, true, 29), (72, true, 29), (73, true, 29), (74, true, 25), (75, true, 29), (76, true, 25), (79, true, 4), (80, true, 7), (82, true, 2), (83, true, 13), (84, true, 17), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 2), (93, true, 1), (95, true, 1), (96, true, 22), (97, true, 18), (98, true, 4), (99, true, 54), (100, true, 18), (101, true, 7), (102, true, 7), (103, true, 11), (104, true, 18), (105, true, 18), (106, true, 18), (107, true, 18), (108, true, 7), (109, true, 11), (110, true, 7), (111, false, 57), (112, true, 253), (113, false, 26)])
    (bcert := [(1188, false, 36), (1189, false, 36), (1190, false, 36), (1192, false, 36), (1193, false, 18), (1196, false, 36), (1197, false, 36), (1198, false, 36), (1204, false, 36), (1206, false, 36), (1208, false, 29), (1220, false, 36), (1221, false, 29), (1222, false, 36), (1224, false, 25), (1225, false, 18), (1228, false, 36), (1229, false, 29), (1230, false, 36), (1236, false, 18), (1238, false, 18), (1240, false, 18), (1252, false, 36), (1253, false, 36), (1254, false, 36), (1256, false, 36), (1257, false, 18), (1260, false, 36), (1261, false, 36), (1262, false, 36), (1268, false, 36), (1270, false, 36), (1272, false, 29), (1284, false, 36), (1285, false, 29), (1286, false, 36), (1288, false, 25), (1289, false, 18), (1292, false, 36), (1293, false, 29), (1294, false, 36), (1300, false, 18), (1302, false, 18), (1304, false, 18), (1316, false, 18), (1317, false, 18), (1318, false, 18), (1320, false, 18), (1324, false, 18), (1325, false, 18), (1326, false, 18), (1332, false, 18), (1334, false, 18), (1336, false, 11), (1348, false, 18), (1349, false, 11), (1350, false, 18), (1352, false, 7), (1356, false, 18), (1357, false, 11), (1358, false, 18), (1380, false, 36), (1381, false, 36), (1382, false, 36), (1384, false, 36), (1385, false, 18), (1388, false, 36), (1389, false, 36), (1390, false, 36), (1396, false, 36), (1398, false, 36), (1400, false, 29), (1412, false, 36), (1413, false, 29), (1414, false, 36), (1416, false, 25), (1417, false, 18), (1420, false, 36), (1421, false, 29), (1422, false, 36), (1428, false, 18), (1430, false, 18), (1432, false, 18), (1444, false, 18), (1445, false, 18), (1446, false, 18), (1448, false, 18), (1452, false, 18), (1453, false, 18), (1454, false, 18), (1460, false, 18), (1462, false, 18), (1464, false, 11), (1476, false, 18), (1477, false, 11), (1478, false, 18), (1480, false, 7), (1484, false, 18), (1485, false, 11), (1486, false, 18), (1508, false, 18), (1509, false, 18), (1510, false, 18), (1512, false, 18), (1516, false, 18), (1517, false, 18), (1518, false, 18), (1524, false, 18), (1526, false, 18), (1528, false, 11), (1540, false, 18), (1541, false, 11), (1542, false, 18), (1544, false, 7), (1548, false, 18), (1549, false, 11), (1550, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
