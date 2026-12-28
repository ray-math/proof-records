import ProofLab.Erdos1011N41S9A5L5R125J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse0)
    (cert := [(1, true, 16), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (9, true, 4), (10, true, 2), (11, true, 6), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 38), (17, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 6), (23, true, 20), (28, true, 6), (29, true, 12), (32, true, 2), (34, true, 4), (37, true, 12), (38, true, 6), (41, true, 6), (44, true, 6), (45, true, 2), (46, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 3), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (68, false, 38), (69, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse0)
    (cert := [(0, true, 40), (3, true, 14), (4, true, 67), (5, true, 67), (6, true, 14), (7, true, 14), (8, true, 10), (10, true, 24), (12, true, 24), (13, true, 14), (14, true, 5), (15, true, 5), (16, true, 96), (18, true, 24), (21, true, 24), (22, true, 24), (24, true, 93), (25, true, 93), (26, true, 93), (27, true, 24), (30, true, 19), (31, true, 29), (32, true, 8), (33, true, 16), (35, true, 40), (36, true, 8), (38, true, 24), (39, true, 13), (40, true, 14), (41, true, 24), (42, true, 14), (43, true, 13), (44, true, 24), (45, true, 1), (47, true, 9), (48, true, 14), (49, true, 9), (50, true, 14), (52, true, 1), (53, true, 12), (54, true, 93), (55, true, 93), (56, true, 40), (57, true, 40), (58, true, 93), (59, true, 14), (60, true, 107), (61, true, 27), (62, true, 27), (63, true, 27), (64, true, 27), (65, true, 27), (66, true, 26), (67, true, 53), (68, false, 96), (69, true, 279)])
    (bcert := [(1126, false, 80), (1134, false, 80), (1142, false, 80), (1158, false, 80), (1166, false, 54), (1174, false, 27), (1190, false, 80), (1198, false, 54), (1206, false, 27), (1222, false, 80), (1230, false, 54), (1238, false, 27), (1252, false, 80), (1253, false, 80), (1254, false, 53), (1256, false, 80), (1257, false, 27), (1260, false, 80), (1261, false, 54), (1262, false, 53), (1268, false, 80), (1270, false, 53), (1272, false, 80), (1284, false, 80), (1285, false, 80), (1286, false, 53), (1288, false, 27), (1289, false, 27), (1292, false, 54), (1293, false, 54), (1294, false, 27), (1300, false, 27), (1304, false, 27), (1316, false, 80), (1317, false, 80), (1318, false, 53), (1320, false, 27), (1321, false, 27), (1324, false, 54), (1325, false, 54), (1326, false, 27), (1332, false, 27), (1336, false, 27), (1348, false, 80), (1349, false, 80), (1350, false, 53), (1352, false, 27), (1353, false, 27), (1356, false, 54), (1357, false, 54), (1358, false, 27), (1364, false, 27), (1368, false, 27), (1380, false, 80), (1381, false, 80), (1382, false, 53), (1384, false, 80), (1385, false, 27), (1388, false, 80), (1389, false, 54), (1390, false, 53), (1396, false, 80), (1398, false, 53), (1400, false, 80), (1412, false, 80), (1413, false, 80), (1414, false, 53), (1416, false, 27), (1417, false, 27), (1420, false, 54), (1421, false, 54), (1422, false, 27), (1428, false, 27), (1432, false, 27), (1444, false, 80), (1445, false, 80), (1446, false, 53), (1448, false, 27), (1449, false, 27), (1452, false, 54), (1453, false, 54), (1454, false, 27), (1460, false, 27), (1464, false, 27), (1476, false, 80), (1477, false, 80), (1478, false, 53), (1480, false, 27), (1481, false, 27), (1484, false, 54), (1485, false, 54), (1486, false, 27), (1492, false, 27), (1496, false, 27), (1508, false, 53), (1509, false, 53), (1510, false, 26), (1512, false, 53), (1516, false, 53), (1517, false, 27), (1518, false, 26), (1524, false, 53), (1526, false, 26), (1528, false, 53), (1540, false, 53), (1541, false, 53), (1542, false, 26), (1548, false, 27), (1549, false, 27), (1572, false, 53), (1573, false, 53), (1574, false, 26), (1580, false, 27), (1581, false, 27), (1604, false, 53), (1605, false, 53), (1606, false, 26), (1612, false, 27)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
