import ProofLab.Erdos1011N41S9A4L5R125J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J101t2_sparse0)
    (cert := [(0, true, 20), (2, true, 40), (4, true, 20), (7, true, 20), (10, true, 18), (11, true, 18), (12, true, 16), (13, true, 2), (14, true, 40), (17, true, 18), (18, true, 18), (20, true, 2), (21, true, 16), (22, true, 10), (23, true, 2), (24, true, 24), (25, true, 18), (26, true, 2), (27, true, 14), (28, true, 20), (35, true, 9), (36, true, 40), (37, true, 40), (38, true, 20), (39, true, 20), (40, true, 40), (42, true, 60), (45, true, 20), (46, true, 20), (47, true, 20), (50, true, 20), (51, true, 20), (52, false, 40)])
    (bcert := [(1126, false, 40), (1134, false, 40), (1142, false, 40), (1158, false, 40), (1166, false, 20), (1174, false, 20), (1190, false, 40), (1198, false, 20), (1206, false, 20), (1222, false, 40), (1230, false, 20), (1238, false, 20), (1252, false, 40), (1253, false, 40), (1254, false, 20), (1256, false, 40), (1257, false, 20), (1260, false, 40), (1261, false, 20), (1262, false, 20), (1268, false, 40), (1270, false, 20), (1272, false, 40), (1284, false, 40), (1285, false, 40), (1286, false, 20), (1288, false, 20), (1289, false, 20), (1292, false, 20), (1293, false, 20), (1300, false, 20), (1304, false, 20), (1316, false, 40), (1317, false, 40), (1318, false, 20), (1320, false, 20), (1321, false, 20), (1324, false, 20), (1325, false, 20), (1332, false, 20), (1336, false, 20), (1348, false, 40), (1349, false, 40), (1350, false, 20), (1352, false, 20), (1356, false, 20), (1364, false, 20), (1380, false, 40), (1381, false, 40), (1382, false, 20), (1384, false, 40), (1385, false, 20), (1388, false, 40), (1389, false, 20), (1390, false, 20), (1396, false, 40), (1398, false, 20), (1400, false, 40), (1412, false, 40), (1413, false, 40), (1414, false, 20), (1416, false, 20), (1417, false, 20), (1420, false, 20), (1421, false, 20), (1428, false, 20), (1432, false, 20), (1444, false, 40), (1445, false, 40), (1446, false, 20), (1448, false, 20), (1449, false, 20), (1452, false, 20), (1453, false, 20), (1460, false, 20), (1464, false, 20), (1476, false, 40), (1477, false, 40), (1478, false, 20), (1480, false, 20), (1484, false, 20), (1492, false, 20), (1508, false, 20), (1509, false, 20), (1512, false, 20), (1516, false, 20), (1524, false, 20), (1528, false, 20), (1540, false, 20), (1541, false, 20), (1572, false, 20), (1573, false, 20), (1604, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J101t2_sparse0)
    (cert := [(0, true, 30), (1, true, 10), (3, true, 10), (4, true, 40), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 4), (11, true, 14), (12, true, 10), (13, true, 4), (15, true, 10), (16, true, 8), (17, true, 6), (18, true, 10), (19, true, 4), (20, true, 12), (21, true, 2), (22, true, 2), (23, true, 18), (24, true, 8), (25, true, 14), (28, true, 28), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 7), (36, true, 40), (37, true, 40), (38, true, 40), (39, true, 40), (40, true, 40), (41, true, 10), (42, true, 90), (43, true, 30), (44, true, 30), (45, true, 30), (46, true, 30), (47, true, 30), (48, true, 22), (49, true, 8), (52, true, 10)])
    (bcert := [(1126, false, 60), (1134, false, 60), (1142, false, 60), (1158, false, 60), (1166, false, 60), (1174, false, 30), (1190, false, 60), (1198, false, 60), (1206, false, 30), (1222, false, 60), (1230, false, 60), (1238, false, 30), (1252, false, 60), (1253, false, 60), (1254, false, 30), (1256, false, 60), (1257, false, 60), (1260, false, 60), (1261, false, 52), (1262, false, 30), (1268, false, 60), (1270, false, 30), (1272, false, 38), (1284, false, 60), (1285, false, 60), (1286, false, 22), (1288, false, 60), (1289, false, 60), (1292, false, 52), (1293, false, 52), (1294, false, 22), (1300, false, 38), (1304, false, 38), (1316, false, 60), (1317, false, 60), (1318, false, 22), (1320, false, 60), (1321, false, 60), (1324, false, 52), (1325, false, 52), (1326, false, 22), (1332, false, 38), (1336, false, 38), (1348, false, 60), (1349, false, 60), (1350, false, 22), (1352, false, 60), (1356, false, 52), (1364, false, 38), (1380, false, 60), (1381, false, 60), (1382, false, 30), (1384, false, 60), (1385, false, 60), (1388, false, 60), (1389, false, 38), (1390, false, 30), (1396, false, 60), (1398, false, 30), (1400, false, 52), (1412, false, 60), (1413, false, 60), (1414, false, 8), (1416, false, 60), (1417, false, 60), (1420, false, 38), (1421, false, 38), (1422, false, 8), (1428, false, 52), (1432, false, 52), (1444, false, 60), (1445, false, 60), (1446, false, 8), (1448, false, 60), (1449, false, 60), (1452, false, 38), (1453, false, 38), (1454, false, 8), (1460, false, 52), (1464, false, 52), (1476, false, 60), (1477, false, 60), (1478, false, 8), (1480, false, 60), (1484, false, 38), (1492, false, 52), (1508, false, 30), (1516, false, 30), (1524, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
