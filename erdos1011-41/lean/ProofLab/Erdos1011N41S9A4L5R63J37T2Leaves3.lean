import ProofLab.Erdos1011N41S9A4L5R63J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t2_sparse3)
    (cert := [(1, true, 10), (3, true, 10), (6, true, 10), (7, true, 10), (8, true, 6), (13, true, 6), (14, true, 2), (15, true, 4), (18, true, 10), (21, true, 10), (22, true, 34), (25, true, 4), (26, true, 2), (28, true, 6), (29, true, 6), (33, true, 6), (36, true, 6), (38, true, 6), (44, true, 4), (45, true, 8), (48, true, 2), (51, true, 10), (52, true, 12), (56, true, 3), (66, false, 10), (67, true, 4), (68, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(297, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t2_sparse3)
    (cert := [(0, true, 66), (1, true, 22), (2, true, 22), (3, true, 66), (4, true, 22), (5, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 22), (13, true, 14), (15, true, 14), (16, true, 66), (17, true, 66), (18, true, 66), (19, true, 22), (20, true, 22), (21, true, 154), (23, true, 66), (24, true, 22), (26, true, 14), (27, true, 22), (28, true, 14), (30, true, 14), (31, true, 22), (32, true, 22), (34, true, 14), (35, true, 22), (37, true, 14), (39, true, 14), (40, true, 22), (41, true, 22), (42, true, 22), (43, true, 8), (44, true, 22), (46, true, 6), (47, true, 22), (48, true, 8), (49, true, 8), (50, true, 2), (51, true, 18), (53, true, 36), (54, true, 22), (55, true, 3), (57, true, 8), (58, true, 66), (59, true, 66), (60, true, 22), (61, true, 132), (62, true, 44), (63, true, 44), (64, true, 44), (65, true, 44), (66, false, 154), (67, true, 184), (68, true, 66), (70, false, 22)])
    (bcert := [(1188, false, 88), (1189, false, 88), (1190, false, 88), (1192, false, 88), (1193, false, 88), (1196, false, 88), (1197, false, 44), (1198, false, 88), (1204, false, 88), (1206, false, 88), (1208, false, 88), (1220, false, 88), (1221, false, 88), (1222, false, 44), (1224, false, 88), (1225, false, 88), (1228, false, 44), (1229, false, 44), (1230, false, 44), (1236, false, 88), (1238, false, 44), (1240, false, 88), (1252, false, 88), (1253, false, 88), (1254, false, 88), (1256, false, 88), (1257, false, 88), (1260, false, 88), (1261, false, 44), (1262, false, 88), (1268, false, 88), (1270, false, 88), (1272, false, 88), (1284, false, 88), (1285, false, 88), (1286, false, 44), (1288, false, 88), (1289, false, 88), (1292, false, 44), (1293, false, 44), (1294, false, 44), (1300, false, 88), (1302, false, 44), (1304, false, 88), (1316, false, 44), (1317, false, 44), (1318, false, 44), (1320, false, 44), (1321, false, 44), (1324, false, 44), (1326, false, 44), (1332, false, 44), (1334, false, 44), (1336, false, 44), (1348, false, 44), (1349, false, 44), (1352, false, 44), (1364, false, 44), (1380, false, 88), (1381, false, 88), (1382, false, 88), (1384, false, 88), (1385, false, 88), (1388, false, 88), (1389, false, 44), (1390, false, 88), (1396, false, 88), (1398, false, 88), (1400, false, 88), (1412, false, 88), (1413, false, 88), (1414, false, 44), (1416, false, 88), (1417, false, 88), (1420, false, 44), (1421, false, 44), (1422, false, 44), (1428, false, 88), (1430, false, 44), (1432, false, 88), (1444, false, 44), (1445, false, 44), (1446, false, 44), (1448, false, 44), (1449, false, 44), (1452, false, 44), (1454, false, 44), (1460, false, 44), (1462, false, 44), (1464, false, 44), (1476, false, 44), (1477, false, 44), (1480, false, 44), (1492, false, 44), (1508, false, 44), (1509, false, 44), (1510, false, 44), (1512, false, 44), (1513, false, 44), (1516, false, 44), (1518, false, 44), (1524, false, 44), (1526, false, 44), (1528, false, 44), (1540, false, 44), (1541, false, 44), (1544, false, 44), (1556, false, 44)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
