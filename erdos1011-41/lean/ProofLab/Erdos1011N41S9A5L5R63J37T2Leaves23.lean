import ProofLab.Erdos1011N41S9A5L5R63J37T2Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse23)
    (cert := [(0, true, 90), (2, true, 21), (4, true, 111), (5, true, 66), (6, true, 12), (7, true, 66), (8, true, 66), (9, true, 24), (10, true, 21), (11, true, 54), (13, true, 54), (15, true, 54), (17, true, 27), (18, true, 26), (21, true, 66), (22, true, 249), (24, true, 111), (25, true, 111), (26, true, 66), (27, true, 66), (28, true, 66), (29, true, 66), (31, true, 54), (32, true, 54), (33, true, 40), (35, true, 13), (36, true, 12), (37, true, 42), (38, true, 54), (40, true, 54), (43, true, 53), (45, true, 51), (46, true, 69), (47, true, 39), (48, true, 14), (49, true, 120), (51, true, 45), (52, true, 42), (53, true, 3), (54, true, 57), (55, true, 60), (57, true, 42), (58, true, 53), (59, true, 45), (61, true, 40), (62, true, 13), (63, true, 45), (64, true, 8), (65, true, 13), (66, true, 12), (67, true, 111), (68, true, 111), (69, true, 66), (70, true, 135), (71, true, 45), (72, true, 45), (73, true, 45), (74, true, 45), (75, true, 45), (76, true, 45), (77, true, 45), (80, true, 111), (81, true, 111), (82, true, 132), (83, true, 78), (84, true, 66), (85, false, 249)])
    (bcert := [(1188, false, 90), (1189, false, 90), (1190, false, 90), (1192, false, 90), (1193, false, 90), (1196, false, 90), (1197, false, 45), (1198, false, 90), (1204, false, 90), (1206, false, 90), (1208, false, 90), (1220, false, 90), (1221, false, 90), (1222, false, 45), (1224, false, 90), (1225, false, 90), (1228, false, 45), (1229, false, 45), (1230, false, 45), (1236, false, 90), (1238, false, 45), (1240, false, 90), (1252, false, 90), (1253, false, 90), (1254, false, 90), (1256, false, 90), (1257, false, 90), (1260, false, 90), (1261, false, 45), (1262, false, 90), (1268, false, 90), (1270, false, 90), (1272, false, 90), (1284, false, 90), (1285, false, 90), (1286, false, 45), (1288, false, 90), (1289, false, 90), (1292, false, 45), (1293, false, 45), (1294, false, 45), (1300, false, 90), (1302, false, 45), (1304, false, 90), (1316, false, 45), (1317, false, 45), (1318, false, 45), (1320, false, 45), (1321, false, 45), (1324, false, 45), (1326, false, 45), (1332, false, 45), (1334, false, 45), (1336, false, 45), (1348, false, 45), (1349, false, 45), (1352, false, 45), (1353, false, 45), (1364, false, 45), (1368, false, 45), (1380, false, 90), (1381, false, 90), (1382, false, 90), (1384, false, 90), (1385, false, 90), (1388, false, 90), (1389, false, 45), (1390, false, 90), (1396, false, 90), (1398, false, 90), (1400, false, 90), (1412, false, 90), (1413, false, 90), (1414, false, 45), (1416, false, 90), (1417, false, 90), (1420, false, 45), (1421, false, 45), (1422, false, 45), (1428, false, 90), (1430, false, 45), (1432, false, 90), (1444, false, 45), (1445, false, 45), (1446, false, 45), (1448, false, 45), (1449, false, 45), (1452, false, 45), (1454, false, 45), (1460, false, 45), (1462, false, 45), (1464, false, 45), (1476, false, 45), (1477, false, 45), (1480, false, 45), (1481, false, 45), (1492, false, 45), (1496, false, 45), (1508, false, 45), (1509, false, 45), (1510, false, 45), (1512, false, 45), (1513, false, 45), (1516, false, 45), (1518, false, 45), (1524, false, 45), (1526, false, 45), (1528, false, 45), (1540, false, 45), (1541, false, 45), (1544, false, 45), (1545, false, 45), (1556, false, 45), (1560, false, 45)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t2_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t2_sparse23)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (25, true, 9), (26, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (32, true, 2), (34, true, 2), (36, true, 2), (39, true, 2), (41, true, 2), (42, true, 2), (44, true, 7), (45, true, 4), (48, true, 2), (50, true, 4), (54, true, 2), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 2), (60, true, 2), (64, true, 1), (68, true, 2), (78, true, 2), (80, true, 2), (81, true, 9), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, false, 2), (87, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
