import ProofLab.Erdos1011SparseS9A5L5B3R127J101T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 2 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t2_sparse2)
    (cert := [(0, true, 15), (1, true, 12), (2, true, 6), (3, true, 15), (4, true, 12), (5, true, 12), (6, true, 6), (7, true, 6), (8, true, 3), (9, true, 3), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 10), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 4), (21, true, 6), (22, true, 7), (23, true, 11), (24, true, 7), (25, true, 9), (26, true, 2), (27, true, 9), (28, true, 3), (29, true, 9), (30, true, 9), (31, true, 12), (32, true, 8), (33, true, 2), (34, true, 3), (35, true, 10), (36, true, 3), (37, true, 4), (38, true, 6), (39, true, 2), (40, true, 8), (41, true, 4), (42, true, 2), (43, true, 18), (44, true, 18), (45, true, 15), (46, true, 15), (47, true, 18), (48, true, 12), (49, true, 9), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 2), (56, true, 1), (57, true, 42)])
    (bcert := [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 5), (1260, false, 6), (1261, false, 3), (1262, false, 6), (1268, false, 6), (1270, false, 4), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 3), (1288, false, 5), (1289, false, 5), (1292, false, 3), (1293, false, 3), (1294, false, 3), (1300, false, 5), (1304, false, 5), (1316, false, 6), (1317, false, 6), (1318, false, 3), (1320, false, 5), (1321, false, 5), (1324, false, 3), (1325, false, 3), (1326, false, 3), (1332, false, 5), (1336, false, 5), (1348, false, 6), (1349, false, 6), (1350, false, 3), (1352, false, 5), (1353, false, 5), (1356, false, 3), (1357, false, 3), (1358, false, 3), (1364, false, 5), (1368, false, 5), (1380, false, 6), (1381, false, 6), (1382, false, 6), (1384, false, 6), (1385, false, 3), (1388, false, 6), (1389, false, 3), (1390, false, 6), (1396, false, 6), (1398, false, 6), (1400, false, 6), (1412, false, 6), (1413, false, 6), (1414, false, 3), (1416, false, 3), (1417, false, 3), (1420, false, 3), (1421, false, 3), (1422, false, 3), (1428, false, 3), (1432, false, 3), (1444, false, 6), (1445, false, 6), (1446, false, 3), (1448, false, 3), (1449, false, 3), (1452, false, 3), (1453, false, 3), (1454, false, 3), (1460, false, 3), (1464, false, 3), (1476, false, 6), (1477, false, 6), (1478, false, 3), (1480, false, 3), (1481, false, 3), (1484, false, 3), (1485, false, 3), (1486, false, 3), (1492, false, 3), (1496, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1512, false, 1), (1516, false, 3), (1518, false, 3), (1524, false, 1), (1526, false, 1), (1528, false, 1), (1540, false, 3), (1541, false, 3), (1572, false, 3), (1573, false, 3), (1604, false, 3), (1605, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

