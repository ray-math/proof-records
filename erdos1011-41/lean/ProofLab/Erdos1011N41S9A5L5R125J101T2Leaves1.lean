import ProofLab.Erdos1011N41S9A5L5R125J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse1)
    (cert := [(0, true, 3), (1, true, 3), (3, true, 22), (4, true, 3), (6, true, 3), (7, true, 3), (8, true, 5), (9, true, 5), (10, true, 3), (12, true, 5), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 2), (17, true, 3), (18, true, 51), (19, true, 5), (20, true, 3), (21, true, 3), (22, true, 2), (23, true, 3), (24, true, 8), (25, true, 26), (30, true, 8), (31, true, 3), (33, true, 13), (35, true, 8), (37, true, 16), (39, true, 8), (43, true, 8), (48, true, 1), (49, true, 3), (50, true, 1), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 2), (56, true, 8), (57, true, 4), (58, true, 3), (59, true, 3), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 3), (72, true, 3), (73, false, 51), (74, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse1)
    (cert := [(0, true, 40), (1, true, 23), (2, true, 73), (4, true, 96), (5, true, 72), (6, true, 23), (7, true, 23), (8, true, 1), (10, true, 24), (11, true, 8), (13, true, 16), (14, true, 1), (15, true, 23), (17, true, 23), (18, true, 145), (20, true, 24), (21, true, 24), (24, true, 24), (26, true, 113), (27, true, 113), (28, true, 113), (29, true, 24), (32, true, 48), (34, true, 24), (36, true, 8), (38, true, 40), (39, true, 24), (40, true, 10), (41, true, 23), (42, true, 23), (43, true, 24), (44, true, 23), (45, true, 10), (46, true, 23), (47, true, 22), (50, true, 2), (52, true, 13), (55, true, 11), (56, true, 24), (57, true, 12), (58, true, 113), (59, true, 113), (60, true, 40), (61, true, 40), (62, true, 113), (63, true, 23), (64, true, 185), (65, true, 56), (66, true, 56), (67, true, 56), (68, true, 56), (69, true, 56), (70, true, 17), (71, true, 73), (72, true, 23), (73, false, 145), (74, true, 339)])
    (bcert := [(1126, false, 129), (1134, false, 129), (1142, false, 129), (1158, false, 129), (1166, false, 112), (1174, false, 56), (1190, false, 129), (1198, false, 112), (1206, false, 56), (1222, false, 129), (1230, false, 112), (1238, false, 56), (1252, false, 129), (1253, false, 129), (1254, false, 73), (1256, false, 129), (1257, false, 56), (1260, false, 129), (1261, false, 112), (1262, false, 73), (1268, false, 129), (1270, false, 73), (1272, false, 129), (1284, false, 129), (1285, false, 129), (1286, false, 73), (1288, false, 56), (1289, false, 56), (1292, false, 112), (1293, false, 112), (1294, false, 56), (1300, false, 56), (1304, false, 56), (1316, false, 129), (1317, false, 129), (1318, false, 73), (1320, false, 56), (1321, false, 56), (1324, false, 112), (1325, false, 112), (1326, false, 56), (1332, false, 56), (1336, false, 56), (1348, false, 129), (1349, false, 129), (1350, false, 73), (1352, false, 56), (1353, false, 56), (1356, false, 112), (1357, false, 112), (1358, false, 56), (1364, false, 56), (1368, false, 56), (1380, false, 129), (1381, false, 129), (1382, false, 73), (1384, false, 129), (1385, false, 56), (1388, false, 129), (1389, false, 112), (1390, false, 73), (1396, false, 129), (1398, false, 73), (1400, false, 129), (1412, false, 129), (1413, false, 129), (1414, false, 73), (1416, false, 56), (1417, false, 56), (1420, false, 112), (1421, false, 112), (1422, false, 56), (1428, false, 56), (1432, false, 56), (1444, false, 129), (1445, false, 129), (1446, false, 73), (1448, false, 56), (1449, false, 56), (1452, false, 112), (1453, false, 112), (1454, false, 56), (1460, false, 56), (1464, false, 56), (1476, false, 129), (1477, false, 129), (1478, false, 73), (1480, false, 56), (1481, false, 56), (1484, false, 112), (1485, false, 112), (1486, false, 56), (1492, false, 56), (1496, false, 56), (1508, false, 73), (1509, false, 73), (1510, false, 17), (1512, false, 73), (1516, false, 73), (1517, false, 56), (1518, false, 17), (1524, false, 73), (1526, false, 17), (1528, false, 73), (1540, false, 73), (1541, false, 73), (1542, false, 17), (1548, false, 56), (1549, false, 56), (1572, false, 73), (1573, false, 73), (1574, false, 17), (1580, false, 56), (1581, false, 56), (1604, false, 73), (1605, false, 73), (1606, false, 17), (1612, false, 56)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
