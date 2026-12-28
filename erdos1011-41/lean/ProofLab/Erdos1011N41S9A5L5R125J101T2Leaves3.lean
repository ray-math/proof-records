import ProofLab.Erdos1011N41S9A5L5R125J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse3)
    (cert := [(1, true, 2), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (11, true, 12), (12, true, 10), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 10), (20, true, 12), (25, true, 12), (26, true, 12), (28, true, 12), (29, true, 12), (31, true, 24), (33, true, 10), (36, true, 10), (39, true, 2), (40, true, 4), (41, true, 2), (42, true, 2), (43, true, 10), (45, true, 2), (46, true, 8), (47, true, 5), (48, true, 1), (49, true, 10), (50, true, 12), (51, true, 12), (53, true, 12), (54, true, 12), (65, true, 12), (66, true, 12), (67, true, 12), (68, true, 12), (69, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t2_sparse3)
    (cert := [(0, true, 36), (2, true, 24), (3, true, 60), (5, true, 60), (6, true, 24), (7, true, 24), (9, true, 24), (10, true, 24), (12, true, 20), (13, true, 24), (14, true, 24), (15, true, 24), (16, true, 60), (17, true, 24), (18, true, 24), (19, true, 20), (21, true, 96), (22, true, 96), (23, true, 96), (24, true, 24), (26, true, 36), (27, true, 12), (29, true, 24), (30, true, 12), (32, true, 36), (33, true, 20), (34, true, 7), (35, true, 7), (36, true, 20), (37, true, 7), (38, true, 7), (39, true, 4), (40, true, 8), (41, true, 4), (42, true, 4), (43, true, 10), (44, true, 10), (45, true, 4), (46, true, 16), (47, true, 10), (48, true, 2), (49, true, 96), (50, true, 96), (51, true, 60), (52, true, 60), (53, true, 96), (54, true, 24), (55, true, 50), (56, true, 7), (57, true, 7), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 7), (63, true, 36), (64, true, 36), (65, true, 24), (66, true, 24), (67, true, 60), (68, true, 24), (69, true, 288)])
    (bcert := [(1126, false, 43), (1134, false, 43), (1142, false, 43), (1158, false, 43), (1166, false, 7), (1174, false, 7), (1190, false, 43), (1198, false, 7), (1206, false, 7), (1222, false, 43), (1230, false, 7), (1238, false, 7), (1252, false, 43), (1253, false, 43), (1254, false, 36), (1256, false, 43), (1257, false, 7), (1260, false, 43), (1261, false, 7), (1262, false, 36), (1268, false, 43), (1270, false, 36), (1272, false, 43), (1284, false, 43), (1285, false, 43), (1286, false, 36), (1288, false, 7), (1289, false, 7), (1292, false, 7), (1293, false, 7), (1300, false, 7), (1304, false, 7), (1316, false, 43), (1317, false, 43), (1318, false, 36), (1320, false, 7), (1321, false, 7), (1324, false, 7), (1325, false, 7), (1332, false, 7), (1336, false, 7), (1348, false, 43), (1349, false, 43), (1350, false, 36), (1352, false, 7), (1353, false, 7), (1356, false, 7), (1357, false, 7), (1364, false, 7), (1368, false, 7), (1380, false, 43), (1381, false, 43), (1382, false, 36), (1384, false, 43), (1385, false, 7), (1388, false, 43), (1389, false, 7), (1390, false, 36), (1396, false, 43), (1398, false, 36), (1400, false, 43), (1412, false, 43), (1413, false, 43), (1414, false, 36), (1416, false, 7), (1417, false, 7), (1420, false, 7), (1421, false, 7), (1428, false, 7), (1432, false, 7), (1444, false, 43), (1445, false, 43), (1446, false, 36), (1448, false, 7), (1449, false, 7), (1452, false, 7), (1453, false, 7), (1460, false, 7), (1464, false, 7), (1476, false, 43), (1477, false, 43), (1478, false, 36), (1480, false, 7), (1481, false, 7), (1484, false, 7), (1485, false, 7), (1492, false, 7), (1496, false, 7), (1508, false, 36), (1509, false, 36), (1510, false, 29), (1512, false, 36), (1516, false, 36), (1518, false, 29), (1524, false, 36), (1526, false, 29), (1528, false, 36), (1540, false, 36), (1541, false, 36), (1542, false, 29), (1572, false, 36), (1573, false, 36), (1574, false, 29), (1604, false, 36), (1605, false, 36), (1606, false, 29)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
