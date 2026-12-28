import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse25)
    (cert := [(0, true, 6), (3, true, 10), (4, true, 2), (5, true, 6), (6, true, 2), (7, true, 2), (8, true, 6), (12, true, 2), (13, true, 2), (14, true, 4), (15, true, 10), (16, true, 6), (20, true, 8), (21, true, 2), (22, true, 10), (25, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (34, true, 2), (36, true, 10), (37, true, 14), (38, true, 10), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 1), (50, true, 8), (51, true, 8), (52, true, 2), (53, true, 10), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 10), (64, true, 8), (65, true, 2), (66, true, 10), (67, true, 4), (69, true, 66), (70, false, 6)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1193, false, 4), (1196, false, 8), (1197, false, 8), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1208, false, 4), (1220, false, 8), (1221, false, 6), (1222, false, 8), (1224, false, 6), (1225, false, 4), (1228, false, 8), (1229, false, 6), (1230, false, 8), (1236, false, 2), (1238, false, 2), (1240, false, 2), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 4), (1260, false, 8), (1261, false, 8), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1272, false, 4), (1284, false, 8), (1285, false, 6), (1286, false, 8), (1288, false, 6), (1289, false, 4), (1292, false, 8), (1293, false, 6), (1294, false, 8), (1300, false, 2), (1302, false, 2), (1304, false, 2), (1316, false, 6), (1317, false, 6), (1318, false, 6), (1320, false, 6), (1321, false, 2), (1324, false, 6), (1325, false, 6), (1326, false, 6), (1332, false, 6), (1334, false, 6), (1336, false, 2), (1348, false, 6), (1349, false, 4), (1350, false, 6), (1352, false, 4), (1353, false, 2), (1356, false, 6), (1357, false, 4), (1358, false, 6), (1380, false, 8), (1381, false, 8), (1382, false, 8), (1384, false, 8), (1385, false, 6), (1388, false, 8), (1389, false, 6), (1390, false, 8), (1396, false, 8), (1398, false, 8), (1400, false, 4), (1412, false, 8), (1413, false, 6), (1414, false, 6), (1416, false, 8), (1417, false, 6), (1420, false, 6), (1421, false, 4), (1422, false, 6), (1428, false, 4), (1430, false, 2), (1432, false, 4), (1444, false, 6), (1445, false, 4), (1446, false, 6), (1448, false, 6), (1449, false, 2), (1452, false, 6), (1453, false, 4), (1454, false, 6), (1460, false, 6), (1462, false, 6), (1464, false, 2), (1476, false, 4), (1477, false, 2), (1478, false, 4), (1480, false, 4), (1481, false, 2), (1484, false, 4), (1485, false, 2), (1486, false, 4), (1508, false, 6), (1509, false, 4), (1510, false, 6), (1512, false, 6), (1513, false, 2), (1516, false, 6), (1517, false, 4), (1518, false, 6), (1524, false, 6), (1526, false, 6), (1528, false, 2), (1540, false, 4), (1541, false, 2), (1542, false, 4), (1544, false, 4), (1545, false, 2), (1548, false, 4), (1549, false, 2), (1550, false, 4), (1572, false, 4), (1573, false, 2), (1574, false, 4), (1576, false, 4), (1580, false, 4), (1581, false, 2), (1582, false, 4), (1588, false, 4), (1590, false, 4), (1604, false, 2), (1606, false, 2), (1608, false, 2), (1612, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse25)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (5, true, 4), (6, true, 4), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 4), (13, true, 4), (14, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 3), (23, true, 1), (24, true, 1), (25, true, 4), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 4), (30, true, 4), (31, true, 1), (32, true, 4), (33, true, 1), (34, true, 2), (35, true, 2), (36, true, 4), (38, true, 2), (40, true, 4), (43, true, 2), (44, true, 3), (45, true, 4), (46, true, 4), (48, true, 1), (49, true, 1), (51, true, 4), (61, true, 4), (64, true, 4), (65, true, 4), (66, true, 2), (67, true, 4), (69, true, 10), (70, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
