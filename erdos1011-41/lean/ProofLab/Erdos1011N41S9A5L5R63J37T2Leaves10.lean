import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse10)
    (cert := [(0, true, 19), (1, true, 28), (2, true, 20), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 1), (8, true, 8), (9, true, 2), (10, true, 2), (12, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 8), (19, true, 78), (21, true, 10), (22, true, 11), (23, true, 10), (24, true, 2), (26, true, 3), (29, true, 3), (30, true, 2), (31, true, 13), (32, true, 1), (34, true, 3), (37, true, 3), (38, true, 1), (39, true, 1), (40, true, 13), (41, true, 1), (43, true, 2), (44, true, 10), (46, true, 2), (47, true, 22), (49, true, 10), (50, true, 18), (51, true, 28), (52, true, 28), (53, true, 29), (54, true, 29), (55, true, 29), (56, true, 29), (57, true, 29), (58, true, 19), (59, true, 10), (63, true, 4), (64, true, 5), (65, true, 2), (66, true, 22), (67, true, 1), (68, true, 4), (69, true, 8), (70, true, 9), (72, true, 2), (73, true, 3), (74, true, 19), (75, true, 29), (76, true, 10), (77, true, 28), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 10), (87, true, 9), (88, true, 10), (89, true, 1), (90, true, 9), (91, true, 9), (92, true, 9), (93, true, 10), (94, true, 8), (95, true, 1), (96, true, 10), (97, false, 78), (98, true, 238), (99, true, 10), (101, true, 21)])
    (bcert := [(1188, false, 19), (1189, false, 19), (1190, false, 19), (1192, false, 19), (1193, false, 9), (1196, false, 19), (1197, false, 19), (1198, false, 19), (1204, false, 19), (1206, false, 19), (1208, false, 10), (1220, false, 19), (1221, false, 9), (1222, false, 18), (1224, false, 19), (1225, false, 9), (1228, false, 19), (1229, false, 9), (1230, false, 18), (1236, false, 10), (1238, false, 10), (1240, false, 10), (1252, false, 19), (1253, false, 19), (1254, false, 19), (1256, false, 19), (1257, false, 9), (1260, false, 19), (1261, false, 19), (1262, false, 19), (1268, false, 19), (1270, false, 19), (1272, false, 10), (1284, false, 19), (1285, false, 9), (1286, false, 18), (1288, false, 19), (1289, false, 9), (1292, false, 19), (1293, false, 9), (1294, false, 18), (1300, false, 10), (1302, false, 10), (1304, false, 10), (1316, false, 10), (1317, false, 10), (1318, false, 10), (1320, false, 10), (1324, false, 10), (1325, false, 10), (1326, false, 10), (1332, false, 10), (1334, false, 10), (1336, false, 1), (1348, false, 10), (1350, false, 9), (1352, false, 10), (1356, false, 10), (1358, false, 9), (1364, false, 1), (1366, false, 1), (1368, false, 1), (1380, false, 18), (1381, false, 18), (1382, false, 18), (1384, false, 18), (1385, false, 8), (1388, false, 18), (1389, false, 18), (1390, false, 18), (1396, false, 18), (1398, false, 18), (1400, false, 9), (1412, false, 18), (1413, false, 8), (1414, false, 17), (1416, false, 18), (1417, false, 8), (1420, false, 18), (1421, false, 8), (1422, false, 17), (1428, false, 9), (1430, false, 9), (1432, false, 9), (1444, false, 9), (1445, false, 9), (1446, false, 9), (1448, false, 9), (1452, false, 9), (1453, false, 9), (1454, false, 9), (1460, false, 9), (1462, false, 9), (1476, false, 9), (1478, false, 8), (1480, false, 9), (1484, false, 9), (1486, false, 8), (1508, false, 9), (1509, false, 9), (1510, false, 9), (1512, false, 9), (1516, false, 9), (1517, false, 9), (1518, false, 9), (1524, false, 9), (1526, false, 9), (1540, false, 9), (1542, false, 8), (1544, false, 9), (1548, false, 9), (1550, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse10)
    (cert := [(5, true, 6), (11, true, 6), (13, true, 6), (14, true, 6), (20, true, 36), (25, true, 6), (27, true, 6), (28, true, 6), (33, true, 6), (35, true, 6), (36, true, 6), (42, true, 22), (45, true, 12), (48, true, 10), (49, true, 2), (52, true, 6), (60, true, 4), (61, true, 8), (62, true, 6), (71, true, 3), (98, false, 36), (99, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
