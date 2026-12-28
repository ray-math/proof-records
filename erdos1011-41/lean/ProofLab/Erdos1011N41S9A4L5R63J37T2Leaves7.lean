import ProofLab.Erdos1011N41S9A4L5R63J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t2_sparse7)
    (cert := [(4, true, 10), (11, true, 10), (12, true, 6), (17, true, 6), (19, true, 6), (22, true, 6), (27, true, 24), (30, true, 2), (31, true, 4), (33, true, 6), (34, true, 6), (38, true, 6), (40, true, 6), (41, true, 6), (44, true, 4), (45, true, 10), (46, true, 10), (48, true, 2), (49, true, 10), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 12), (58, true, 3), (70, true, 24), (73, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t2_sparse7)
    (cert := [(0, true, 240), (1, true, 56), (2, true, 8), (3, true, 80), (4, true, 240), (5, true, 15), (6, true, 61), (7, true, 80), (8, true, 65), (9, true, 75), (10, true, 80), (13, true, 80), (14, true, 80), (15, true, 24), (16, true, 24), (17, true, 5), (18, true, 24), (19, true, 5), (20, true, 240), (21, true, 240), (23, true, 24), (24, true, 16), (25, true, 8), (26, true, 80), (28, true, 145), (29, true, 24), (31, true, 5), (32, true, 24), (33, true, 5), (34, true, 5), (35, true, 24), (36, true, 16), (37, true, 8), (38, true, 5), (39, true, 24), (40, true, 5), (41, true, 5), (42, true, 24), (43, true, 24), (44, true, 240), (45, true, 240), (46, true, 240), (47, true, 24), (48, true, 4), (49, true, 72), (50, true, 9), (51, true, 5), (52, true, 19), (53, true, 10), (55, true, 75), (56, true, 85), (57, true, 24), (59, true, 5), (60, true, 19), (61, true, 16), (62, true, 240), (63, true, 240), (64, true, 480), (65, true, 160), (66, true, 160), (67, true, 160), (68, true, 160), (69, true, 80), (70, true, 720), (71, true, 475), (73, true, 145)])
    (bcert := [(1188, false, 320), (1189, false, 320), (1190, false, 320), (1192, false, 320), (1193, false, 320), (1196, false, 320), (1197, false, 160), (1198, false, 320), (1204, false, 320), (1206, false, 320), (1208, false, 320), (1220, false, 320), (1221, false, 320), (1222, false, 160), (1224, false, 320), (1225, false, 320), (1228, false, 160), (1229, false, 160), (1230, false, 160), (1236, false, 320), (1238, false, 160), (1240, false, 320), (1252, false, 320), (1253, false, 320), (1254, false, 320), (1256, false, 320), (1257, false, 320), (1260, false, 320), (1261, false, 160), (1262, false, 320), (1268, false, 320), (1270, false, 320), (1272, false, 320), (1284, false, 320), (1285, false, 320), (1286, false, 160), (1288, false, 320), (1289, false, 320), (1292, false, 160), (1293, false, 160), (1294, false, 160), (1300, false, 320), (1302, false, 160), (1304, false, 320), (1316, false, 160), (1317, false, 160), (1318, false, 160), (1320, false, 160), (1321, false, 160), (1324, false, 160), (1326, false, 160), (1332, false, 160), (1334, false, 160), (1336, false, 160), (1348, false, 160), (1349, false, 160), (1352, false, 160), (1364, false, 160), (1380, false, 320), (1381, false, 320), (1382, false, 320), (1384, false, 320), (1385, false, 320), (1388, false, 320), (1389, false, 160), (1390, false, 320), (1396, false, 320), (1398, false, 320), (1400, false, 320), (1412, false, 320), (1413, false, 320), (1414, false, 160), (1416, false, 320), (1417, false, 320), (1420, false, 160), (1421, false, 160), (1422, false, 160), (1428, false, 320), (1430, false, 160), (1432, false, 320), (1444, false, 160), (1445, false, 160), (1446, false, 160), (1448, false, 160), (1449, false, 160), (1452, false, 160), (1454, false, 160), (1460, false, 160), (1462, false, 160), (1464, false, 160), (1476, false, 160), (1477, false, 160), (1480, false, 160), (1492, false, 160), (1508, false, 160), (1509, false, 160), (1510, false, 160), (1512, false, 160), (1513, false, 160), (1516, false, 160), (1518, false, 160), (1524, false, 160), (1526, false, 160), (1528, false, 160), (1540, false, 160), (1541, false, 160), (1544, false, 160), (1556, false, 160)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
