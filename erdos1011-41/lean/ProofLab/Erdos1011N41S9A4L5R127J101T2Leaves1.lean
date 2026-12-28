import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse1)
    (cert := [(0, true, 10), (1, true, 47), (3, true, 10), (9, true, 14), (10, true, 10), (11, true, 10), (13, true, 10), (14, true, 7), (15, true, 7), (17, true, 7), (28, true, 47), (29, true, 7), (30, true, 7), (32, true, 81), (33, true, 44), (42, true, 21), (45, true, 21), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 5), (51, true, 37), (55, true, 14), (56, true, 10), (63, true, 10), (68, true, 10), (72, true, 7), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (79, true, 20), (85, true, 10), (88, true, 10), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (97, false, 47), (98, false, 44), (99, true, 74), (100, false, 58)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1261, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 10), (1288, false, 10), (1289, false, 10), (1292, false, 10), (1293, false, 10), (1294, false, 10), (1316, false, 10), (1317, false, 10), (1318, false, 10), (1320, false, 10), (1321, false, 10), (1324, false, 10), (1325, false, 10), (1326, false, 10), (1348, false, 10), (1349, false, 10), (1350, false, 10), (1352, false, 10), (1356, false, 10), (1380, false, 10), (1381, false, 10), (1382, false, 10), (1384, false, 10), (1385, false, 10), (1388, false, 10), (1389, false, 10), (1390, false, 10), (1396, false, 10), (1398, false, 10), (1412, false, 10), (1413, false, 10), (1414, false, 10), (1416, false, 10), (1417, false, 10), (1420, false, 10), (1421, false, 10), (1422, false, 10), (1444, false, 10), (1445, false, 10), (1446, false, 10), (1448, false, 10), (1449, false, 10), (1452, false, 10), (1453, false, 10), (1454, false, 10), (1476, false, 10), (1477, false, 10), (1478, false, 10), (1480, false, 10), (1484, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse1)
    (cert := [(0, true, 36), (1, true, 300), (2, true, 8), (3, true, 60), (4, true, 4), (5, true, 4), (6, true, 32), (7, true, 4), (8, true, 4), (10, true, 52), (11, true, 52), (12, true, 7), (13, true, 52), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 4), (20, true, 3), (21, true, 24), (22, true, 7), (23, true, 24), (24, true, 1), (25, true, 5), (26, true, 1), (27, true, 7), (28, true, 346), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 276), (34, true, 7), (35, true, 24), (36, true, 7), (37, true, 24), (38, true, 7), (39, true, 6), (40, true, 1), (41, true, 16), (43, true, 7), (44, true, 16), (46, true, 4), (48, true, 8), (49, true, 8), (52, true, 28), (53, true, 304), (54, true, 60), (55, true, 16), (57, true, 7), (58, true, 4), (59, true, 4), (60, true, 1), (61, true, 2), (62, true, 4), (64, true, 7), (65, true, 4), (66, true, 7), (67, true, 4), (69, true, 7), (70, true, 3), (71, true, 1), (73, true, 60), (74, true, 60), (75, true, 36), (76, true, 36), (77, true, 53), (78, true, 8), (79, true, 32), (80, true, 24), (81, true, 24), (82, true, 24), (83, true, 24), (84, true, 4), (86, true, 4), (87, true, 4), (89, true, 4), (90, true, 4), (92, true, 4), (93, true, 4), (95, true, 28), (96, true, 24), (97, false, 346), (98, false, 284), (100, true, 376)])
    (bcert := [(1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1257, false, 4), (1260, false, 28), (1262, false, 28), (1268, false, 28), (1270, false, 28), (1272, false, 28), (1284, false, 28), (1285, false, 28), (1288, false, 4), (1289, false, 4), (1300, false, 4), (1304, false, 4), (1316, false, 28), (1317, false, 28), (1320, false, 4), (1321, false, 4), (1332, false, 4), (1336, false, 4), (1348, false, 28), (1349, false, 28), (1352, false, 4), (1364, false, 4), (1380, false, 28), (1381, false, 28), (1382, false, 28), (1384, false, 28), (1385, false, 4), (1388, false, 28), (1390, false, 28), (1396, false, 28), (1398, false, 28), (1400, false, 28), (1412, false, 28), (1413, false, 28), (1416, false, 4), (1417, false, 4), (1428, false, 4), (1432, false, 4), (1444, false, 28), (1445, false, 28), (1448, false, 4), (1449, false, 4), (1460, false, 4), (1464, false, 4), (1476, false, 28), (1477, false, 28), (1480, false, 4), (1492, false, 4), (1508, false, 24), (1509, false, 24), (1510, false, 24), (1512, false, 24), (1516, false, 24), (1518, false, 24), (1524, false, 24), (1526, false, 24), (1528, false, 24), (1540, false, 24), (1541, false, 24), (1572, false, 24), (1573, false, 24), (1604, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
