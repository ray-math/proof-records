import ProofLab.Erdos1011N41S9A5L5R111J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R111J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R111J101t2_sparse0)
    (cert := [(0, true, 110), (1, true, 110), (2, true, 220), (3, true, 110), (4, true, 22), (5, true, 110), (6, true, 110), (7, true, 88), (8, true, 22), (9, true, 176), (10, true, 78), (11, true, 74), (12, true, 4), (13, true, 198), (14, true, 78), (15, true, 78), (16, true, 88), (17, true, 110), (18, true, 110), (19, true, 88), (20, true, 110), (21, true, 44), (22, true, 22), (23, true, 220), (24, true, 36), (25, true, 42), (26, true, 110), (27, true, 78), (28, true, 78), (29, true, 110), (30, true, 46), (31, true, 32), (32, true, 32), (33, true, 32), (34, true, 14), (35, true, 32), (36, true, 46), (37, true, 14), (38, true, 64), (39, true, 39), (40, true, 60), (41, true, 220), (42, true, 220), (43, true, 220), (44, true, 220), (45, true, 220), (46, true, 110), (47, true, 330), (48, true, 110), (49, true, 110), (50, true, 110), (51, true, 110), (52, true, 110), (53, true, 110)])
    (bcert := [(1140, false, 220), (1142, false, 220), (1144, false, 220), (1172, false, 220), (1174, false, 110), (1176, false, 220), (1204, false, 220), (1206, false, 110), (1208, false, 220), (1236, false, 220), (1238, false, 110), (1240, false, 220), (1252, false, 220), (1253, false, 220), (1254, false, 220), (1256, false, 220), (1257, false, 220), (1260, false, 220), (1261, false, 110), (1262, false, 220), (1268, false, 110), (1270, false, 110), (1272, false, 110), (1284, false, 220), (1285, false, 220), (1286, false, 110), (1288, false, 220), (1289, false, 220), (1292, false, 110), (1293, false, 110), (1294, false, 110), (1300, false, 110), (1304, false, 110), (1316, false, 220), (1317, false, 220), (1318, false, 110), (1320, false, 220), (1321, false, 220), (1324, false, 110), (1325, false, 110), (1326, false, 110), (1332, false, 110), (1336, false, 110), (1348, false, 220), (1349, false, 220), (1350, false, 110), (1352, false, 220), (1353, false, 220), (1356, false, 110), (1357, false, 110), (1358, false, 110), (1364, false, 110), (1368, false, 110), (1380, false, 220), (1381, false, 220), (1382, false, 220), (1384, false, 220), (1385, false, 220), (1388, false, 220), (1389, false, 110), (1390, false, 220), (1396, false, 110), (1398, false, 110), (1400, false, 110), (1412, false, 220), (1413, false, 220), (1414, false, 110), (1416, false, 220), (1417, false, 220), (1420, false, 110), (1421, false, 110), (1422, false, 110), (1428, false, 110), (1432, false, 110), (1444, false, 220), (1445, false, 220), (1446, false, 110), (1448, false, 220), (1449, false, 220), (1452, false, 110), (1453, false, 110), (1454, false, 110), (1460, false, 110), (1464, false, 110), (1476, false, 220), (1477, false, 220), (1478, false, 110), (1480, false, 220), (1481, false, 220), (1484, false, 110), (1485, false, 110), (1486, false, 110), (1492, false, 110), (1496, false, 110), (1508, false, 110), (1509, false, 110), (1510, false, 110), (1512, false, 110), (1513, false, 110), (1516, false, 110), (1518, false, 110), (1540, false, 110), (1541, false, 110), (1544, false, 110), (1545, false, 110), (1572, false, 110), (1573, false, 110), (1576, false, 110), (1577, false, 110), (1604, false, 110), (1605, false, 110), (1608, false, 110)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
