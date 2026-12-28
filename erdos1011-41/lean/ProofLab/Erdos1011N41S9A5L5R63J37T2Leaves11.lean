import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse11)
    (cert := [(0, true, 176), (1, true, 176), (2, true, 44), (3, true, 76), (4, true, 22), (6, true, 100), (7, true, 176), (9, true, 176), (10, true, 176), (11, true, 176), (14, true, 46), (15, true, 46), (17, true, 154), (18, true, 16), (19, true, 30), (20, true, 132), (21, true, 22), (24, true, 154), (25, true, 46), (26, true, 46), (27, true, 54), (28, true, 84), (29, true, 84), (30, true, 176), (31, true, 946), (32, true, 1164), (34, true, 46), (35, true, 154), (36, true, 46), (37, true, 154), (38, true, 132), (39, true, 22), (40, true, 46), (41, true, 46), (44, true, 222), (45, true, 154), (46, true, 46), (47, true, 154), (48, true, 154), (49, true, 46), (50, true, 46), (54, true, 222), (58, true, 46), (59, true, 330), (60, true, 46), (61, true, 46), (62, true, 176), (63, true, 176), (64, true, 44), (65, true, 22), (66, true, 88), (68, true, 132), (69, true, 44), (70, true, 22), (71, true, 176), (72, true, 88), (73, true, 132), (75, true, 46), (77, true, 222), (81, true, 222), (83, true, 23), (84, true, 43), (86, true, 22), (87, true, 176), (88, true, 176), (89, true, 132), (98, true, 176), (99, false, 946), (101, false, 1164)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse11)
    (cert := [(0, true, 10), (1, true, 2), (3, true, 1), (4, true, 5), (5, true, 8), (7, true, 6), (8, true, 4), (10, true, 6), (11, true, 2), (12, true, 2), (13, true, 2), (16, true, 5), (17, true, 1), (21, true, 6), (22, true, 2), (23, true, 4), (27, true, 5), (30, true, 6), (31, true, 40), (33, true, 6), (35, true, 6), (37, true, 6), (38, true, 6), (42, true, 4), (43, true, 1), (45, true, 6), (47, true, 6), (48, true, 6), (51, true, 1), (52, true, 1), (53, true, 3), (55, true, 4), (56, true, 4), (57, true, 10), (59, true, 12), (62, true, 5), (63, true, 6), (64, true, 6), (67, true, 4), (68, true, 6), (69, true, 2), (71, true, 10), (74, true, 6), (76, true, 5), (78, true, 4), (79, true, 2), (80, true, 3), (82, true, 4), (84, true, 2), (85, true, 1), (87, true, 10), (88, true, 10), (89, true, 6), (90, true, 12), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 4), (98, true, 6), (99, false, 40), (100, true, 18), (101, true, 6)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1193, false, 8), (1196, false, 8), (1197, false, 4), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1208, false, 8), (1220, false, 8), (1221, false, 8), (1222, false, 4), (1224, false, 8), (1225, false, 8), (1228, false, 4), (1229, false, 4), (1230, false, 4), (1236, false, 8), (1238, false, 4), (1240, false, 8), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1261, false, 4), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1286, false, 4), (1288, false, 8), (1289, false, 8), (1292, false, 4), (1293, false, 4), (1294, false, 4), (1300, false, 8), (1302, false, 4), (1304, false, 8), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1320, false, 4), (1321, false, 4), (1324, false, 4), (1326, false, 4), (1332, false, 4), (1334, false, 4), (1336, false, 4), (1348, false, 4), (1349, false, 4), (1352, false, 4), (1353, false, 4), (1364, false, 4), (1368, false, 4), (1380, false, 8), (1381, false, 8), (1382, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1389, false, 4), (1390, false, 8), (1396, false, 8), (1398, false, 8), (1400, false, 8), (1412, false, 8), (1413, false, 8), (1414, false, 4), (1416, false, 8), (1417, false, 8), (1420, false, 4), (1421, false, 4), (1422, false, 4), (1428, false, 8), (1430, false, 4), (1432, false, 8), (1444, false, 4), (1445, false, 4), (1446, false, 4), (1448, false, 4), (1449, false, 4), (1452, false, 4), (1454, false, 4), (1460, false, 4), (1462, false, 4), (1464, false, 4), (1476, false, 4), (1477, false, 4), (1480, false, 4), (1481, false, 4), (1492, false, 4), (1496, false, 4), (1508, false, 4), (1509, false, 4), (1510, false, 4), (1512, false, 4), (1513, false, 4), (1516, false, 4), (1518, false, 4), (1524, false, 4), (1526, false, 4), (1528, false, 4), (1540, false, 4), (1541, false, 4), (1544, false, 4), (1545, false, 4), (1556, false, 4), (1560, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
