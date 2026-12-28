import ProofLab.Erdos1011N41S9A5L5R111J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R111J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 37 2 ++ [⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 37 2 ++ [⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R111J37t2_sparse0)
    (cert := [(0, true, 176), (1, true, 176), (2, true, 176), (4, true, 176), (5, true, 176), (6, true, 176), (7, true, 176), (9, true, 110), (10, true, 176), (11, true, 66), (18, true, 66), (19, true, 176), (20, true, 42), (21, true, 42), (22, true, 176), (23, true, 66), (25, true, 88), (26, true, 154), (27, true, 42), (28, true, 42), (29, true, 418), (33, true, 22), (34, true, 220), (36, true, 242), (37, true, 42), (38, true, 176), (39, true, 66), (40, true, 110), (41, true, 264), (42, true, 110), (44, true, 42), (45, true, 42), (46, true, 42), (47, true, 50), (48, true, 134), (49, true, 76), (50, true, 24), (51, true, 42), (53, true, 16), (54, true, 134), (55, true, 134), (56, true, 176), (57, true, 66), (59, true, 110), (60, true, 374), (61, true, 242), (64, true, 42), (65, true, 79), (68, true, 176), (69, true, 176), (80, false, 418)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R111J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 37 2 ++ [⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 37 2 ++ [⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R111J37t2_sparse0)
    (cert := [(0, true, 132), (3, true, 66), (4, true, 110), (6, true, 77), (7, true, 44), (8, true, 11), (9, true, 77), (10, true, 77), (11, true, 55), (12, true, 22), (13, true, 11), (14, true, 11), (15, true, 22), (16, true, 22), (17, true, 22), (18, true, 33), (19, true, 33), (20, true, 10), (21, true, 10), (22, true, 33), (24, true, 33), (26, true, 66), (27, true, 10), (28, true, 10), (30, true, 132), (31, true, 99), (32, true, 99), (33, true, 66), (35, true, 66), (37, true, 10), (38, true, 66), (40, true, 66), (42, true, 132), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 47), (48, true, 67), (49, true, 28), (51, true, 10), (52, true, 33), (53, true, 8), (54, true, 67), (55, true, 67), (56, true, 66), (58, true, 66), (59, true, 132), (62, true, 33), (63, true, 33), (66, true, 10), (67, true, 56), (68, true, 132), (69, true, 132), (70, true, 77), (71, true, 121), (72, true, 33), (73, true, 33), (74, true, 33), (75, true, 55), (76, true, 33), (77, true, 33), (78, true, 33), (79, true, 22), (80, true, 330)])
    (bcert := [(1140, false, 66), (1142, false, 66), (1144, false, 66), (1172, false, 66), (1174, false, 33), (1176, false, 66), (1204, false, 66), (1206, false, 66), (1208, false, 33), (1236, false, 33), (1238, false, 33), (1240, false, 33), (1252, false, 88), (1253, false, 88), (1254, false, 88), (1256, false, 88), (1257, false, 88), (1260, false, 88), (1261, false, 33), (1262, false, 88), (1268, false, 33), (1270, false, 33), (1272, false, 33), (1284, false, 88), (1285, false, 88), (1286, false, 55), (1288, false, 88), (1289, false, 88), (1292, false, 33), (1293, false, 33), (1294, false, 33), (1300, false, 33), (1304, false, 33), (1316, false, 88), (1317, false, 55), (1318, false, 88), (1320, false, 55), (1321, false, 55), (1324, false, 88), (1325, false, 33), (1326, false, 88), (1332, false, 33), (1334, false, 33), (1348, false, 55), (1349, false, 55), (1350, false, 55), (1352, false, 55), (1353, false, 55), (1356, false, 33), (1357, false, 33), (1358, false, 33), (1380, false, 88), (1381, false, 88), (1382, false, 88), (1384, false, 88), (1385, false, 88), (1388, false, 88), (1389, false, 33), (1390, false, 88), (1396, false, 33), (1398, false, 33), (1400, false, 33), (1412, false, 88), (1413, false, 88), (1414, false, 55), (1416, false, 88), (1417, false, 88), (1420, false, 33), (1421, false, 33), (1422, false, 33), (1428, false, 33), (1432, false, 33), (1444, false, 88), (1445, false, 55), (1446, false, 88), (1448, false, 55), (1449, false, 55), (1452, false, 88), (1453, false, 33), (1454, false, 88), (1460, false, 33), (1462, false, 33), (1476, false, 55), (1477, false, 55), (1478, false, 55), (1480, false, 55), (1481, false, 55), (1484, false, 33), (1485, false, 33), (1486, false, 33), (1508, false, 55), (1509, false, 55), (1510, false, 55), (1512, false, 55), (1513, false, 55), (1516, false, 55), (1518, false, 55), (1540, false, 55), (1541, false, 55), (1542, false, 22), (1544, false, 55), (1545, false, 55), (1572, false, 55), (1573, false, 22), (1574, false, 55), (1576, false, 22), (1577, false, 22), (1580, false, 55), (1582, false, 55), (1604, false, 22), (1605, false, 22), (1606, false, 22), (1608, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
