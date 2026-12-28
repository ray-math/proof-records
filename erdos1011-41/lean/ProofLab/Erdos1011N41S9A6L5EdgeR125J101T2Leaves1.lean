import ProofLab.Erdos1011N41S9A6L5EdgeR125J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse1)
    (cert := [(0, true, 6), (1, true, 18), (2, true, 30), (4, true, 30), (5, true, 18), (6, true, 18), (8, true, 36), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 24), (13, true, 36), (14, true, 6), (15, true, 12), (16, true, 12), (17, true, 6), (18, true, 5), (19, true, 5), (21, true, 3), (22, true, 4), (23, true, 1), (25, true, 18), (26, true, 18), (28, true, 3), (29, true, 21), (30, true, 24), (31, true, 12), (32, true, 6), (34, true, 24), (35, true, 12), (38, true, 18), (40, true, 12), (41, true, 24), (44, true, 3), (45, true, 6), (47, true, 3), (48, true, 6), (49, true, 3), (51, true, 3), (53, true, 3), (56, true, 12), (57, true, 9), (58, true, 6), (60, true, 3), (61, true, 6), (63, true, 36), (64, true, 36), (65, true, 24), (66, true, 24), (67, true, 18), (68, true, 13), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 1), (77, true, 6), (78, true, 6), (79, true, 6), (82, true, 45)])
    (bcert := [(1126, false, 13), (1134, false, 13), (1142, false, 13), (1158, false, 13), (1166, false, 7), (1174, false, 1), (1190, false, 13), (1198, false, 7), (1206, false, 1), (1222, false, 13), (1230, false, 7), (1238, false, 1), (1252, false, 7), (1253, false, 7), (1254, false, 7), (1256, false, 7), (1257, false, 1), (1260, false, 7), (1261, false, 1), (1262, false, 7), (1268, false, 7), (1270, false, 1), (1272, false, 7), (1284, false, 7), (1285, false, 7), (1286, false, 7), (1288, false, 1), (1289, false, 1), (1292, false, 1), (1293, false, 1), (1294, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 7), (1317, false, 7), (1318, false, 7), (1320, false, 1), (1321, false, 1), (1324, false, 1), (1325, false, 1), (1326, false, 1), (1332, false, 1), (1336, false, 1), (1348, false, 7), (1349, false, 7), (1350, false, 7), (1352, false, 1), (1353, false, 1), (1356, false, 1), (1357, false, 1), (1358, false, 1), (1364, false, 1), (1368, false, 1), (1380, false, 12), (1381, false, 12), (1382, false, 12), (1384, false, 12), (1385, false, 6), (1388, false, 12), (1389, false, 6), (1390, false, 12), (1396, false, 12), (1398, false, 6), (1400, false, 12), (1412, false, 12), (1413, false, 12), (1414, false, 12), (1416, false, 6), (1417, false, 6), (1420, false, 6), (1421, false, 6), (1422, false, 6), (1428, false, 6), (1432, false, 6), (1444, false, 12), (1445, false, 12), (1446, false, 12), (1448, false, 6), (1449, false, 6), (1452, false, 6), (1453, false, 6), (1454, false, 6), (1460, false, 6), (1464, false, 6), (1476, false, 12), (1477, false, 12), (1478, false, 12), (1480, false, 6), (1481, false, 6), (1484, false, 6), (1485, false, 6), (1486, false, 6), (1492, false, 6), (1496, false, 6), (1508, false, 6), (1509, false, 6), (1510, false, 6), (1512, false, 6), (1516, false, 6), (1518, false, 6), (1524, false, 6), (1528, false, 6), (1540, false, 6), (1541, false, 6), (1542, false, 6), (1572, false, 6), (1573, false, 6), (1574, false, 6), (1604, false, 6), (1605, false, 6), (1606, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 2 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse1)
    (cert := [(1, true, 16), (2, true, 16), (3, true, 8), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 8), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (15, true, 10), (17, true, 10), (20, true, 16), (21, true, 8), (24, true, 128), (25, true, 10), (26, true, 10), (27, true, 24), (33, true, 10), (34, true, 16), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 4), (40, true, 16), (41, true, 12), (42, true, 6), (43, true, 24), (46, true, 24), (50, true, 24), (51, true, 16), (52, true, 8), (53, true, 8), (54, true, 16), (55, true, 48), (59, true, 5), (62, true, 7), (63, true, 16), (64, true, 16), (65, true, 16), (66, true, 8), (67, true, 16), (82, false, 128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
