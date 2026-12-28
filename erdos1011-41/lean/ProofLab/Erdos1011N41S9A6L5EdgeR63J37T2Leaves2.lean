import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse2)
    (cert := [(1, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (9, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 32), (17, true, 4), (20, true, 1), (22, true, 1), (24, true, 1), (26, true, 4), (29, true, 32), (30, true, 4), (31, true, 4), (32, true, 4), (34, true, 1), (35, true, 28), (38, true, 1), (40, true, 1), (42, true, 4), (45, true, 1), (47, true, 1), (49, true, 1), (51, true, 4), (55, true, 2), (56, true, 3), (57, true, 4), (59, true, 3), (60, true, 2), (62, true, 3), (63, true, 2), (65, true, 4), (66, true, 4), (68, true, 8), (72, true, 1), (74, true, 1), (77, true, 4), (78, true, 4), (101, true, 4), (103, true, 8), (104, true, 32), (105, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse2)
    (cert := [(0, true, 24), (2, true, 12), (4, true, 28), (7, true, 8), (8, true, 24), (10, true, 12), (11, true, 16), (12, true, 28), (13, true, 28), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 4), (19, true, 4), (20, true, 7), (21, true, 7), (23, true, 2), (24, true, 7), (25, true, 2), (27, true, 2), (28, true, 2), (30, true, 24), (31, true, 24), (32, true, 24), (33, true, 7), (36, true, 20), (37, true, 20), (38, true, 7), (39, true, 2), (40, true, 7), (41, true, 2), (43, true, 2), (44, true, 2), (45, true, 1), (46, true, 6), (47, true, 7), (48, true, 2), (49, true, 7), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 13), (56, true, 14), (58, true, 13), (59, true, 8), (60, true, 6), (61, true, 4), (62, true, 17), (63, true, 10), (64, true, 4), (67, true, 12), (69, true, 8), (70, true, 4), (71, true, 4), (73, true, 7), (75, true, 3), (76, true, 24), (77, true, 20), (78, true, 20), (79, true, 6), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 4), (100, true, 4), (101, true, 24), (103, true, 48), (105, true, 40)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 4), (1196, false, 4), (1198, false, 4), (1204, false, 4), (1208, false, 4), (1220, false, 4), (1221, false, 4), (1222, false, 4), (1224, false, 4), (1225, false, 4), (1228, false, 4), (1230, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 4), (1288, false, 4), (1289, false, 4), (1292, false, 4), (1294, false, 4), (1300, false, 4), (1304, false, 4), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1321, false, 2), (1324, false, 2), (1326, false, 2), (1332, false, 2), (1336, false, 2), (1348, false, 2), (1349, false, 2), (1350, false, 2), (1352, false, 2), (1353, false, 2), (1356, false, 2), (1358, false, 2), (1364, false, 2), (1368, false, 2), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1385, false, 4), (1388, false, 4), (1390, false, 4), (1396, false, 4), (1400, false, 4), (1412, false, 4), (1413, false, 4), (1414, false, 4), (1416, false, 4), (1417, false, 4), (1420, false, 4), (1422, false, 4), (1428, false, 4), (1432, false, 4), (1444, false, 2), (1445, false, 2), (1446, false, 2), (1448, false, 2), (1449, false, 2), (1452, false, 2), (1454, false, 2), (1460, false, 2), (1464, false, 2), (1476, false, 2), (1477, false, 2), (1478, false, 2), (1480, false, 2), (1481, false, 2), (1484, false, 2), (1486, false, 2), (1492, false, 2), (1496, false, 2), (1508, false, 2), (1509, false, 2), (1510, false, 2), (1512, false, 2), (1513, false, 2), (1516, false, 2), (1518, false, 2), (1524, false, 2), (1528, false, 2), (1540, false, 2), (1541, false, 2), (1542, false, 2), (1544, false, 2), (1545, false, 2), (1548, false, 2), (1550, false, 2), (1556, false, 2), (1560, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
