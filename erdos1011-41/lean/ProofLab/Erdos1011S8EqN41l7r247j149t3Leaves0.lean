import ProofLab.Erdos1011S8EqN41l7r247j149t3RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T3 잎 2개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t3Rows [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 868), (21, true, 812), (30, true, 856), (36, true, 56), (43, true, 12), (46, true, 812), (52, true, 824), (66, true, 12), (77, true, 12), (90, true, 12), (93, true, 20), (97, true, 12), (105, true, 24), (108, true, 24), (113, true, 44), (139, true, 20), (148, true, 794), (160, true, 24), (165, true, 4), (167, true, 2), (173, true, 6), (180, true, 6), (186, true, 20), (188, true, 24), (193, true, 2), (197, true, 20), (205, true, 838), (212, true, 44), (213, true, 24), (214, true, 30), (218, true, 814), (227, true, 838), (235, true, 12), (472, true, 68), (473, true, 862), (475, true, 838), (476, true, 74), (477, true, 24), (490, true, 98), (493, true, 20), (644, true, 12), (668, true, 12), (670, true, 12), (675, true, 24), (699, true, 696), (702, true, 12), (707, true, 6), (711, true, 6), (713, true, 6), (717, true, 6), (723, true, 720), (729, true, 696), (733, true, 720), (734, true, 12), (891, false, 696), (895, false, 6), (897, false, 24), (1003, true, 12), (1015, true, 12), (1016, true, 12), (1032, true, 12), (1048, true, 12), (1172, true, 12), (1173, true, 36), (1177, true, 12), (1178, true, 36), (1182, true, 12), (1183, true, 36), (1187, true, 12), (1188, true, 36), (1192, true, 12), (1193, true, 36), (1198, true, 12), (1199, true, 36), (1204, true, 12), (1205, true, 36), (1210, true, 12), (1211, true, 36), (1215, true, 12), (1216, true, 36), (1220, true, 12), (1221, true, 36), (1225, true, 12), (1226, true, 36), (1230, true, 12), (1231, true, 36), (1235, true, 12), (1236, true, 36), (1240, true, 12), (1241, true, 36), (1245, true, 12), (1246, true, 36), (1250, true, 12), (1251, true, 36), (1255, true, 12), (1256, true, 36), (1260, true, 12), (1261, true, 36), (1267, true, 24), (1269, false, 24), (1272, true, 12), (1273, true, 36), (1278, true, 12), (1279, true, 36), (1283, true, 12), (1284, true, 36), (1288, true, 12), (1289, true, 36), (1293, true, 12), (1294, true, 36), (1299, true, 12), (1300, true, 36), (1305, true, 12), (1306, true, 36), (1310, true, 12), (1311, true, 36), (1315, true, 12), (1316, true, 36), (1320, true, 12), (1321, true, 36), (1325, true, 12), (1326, true, 36), (1330, true, 12), (1331, true, 36), (1335, true, 12), (1336, true, 36), (1340, true, 12), (1341, true, 36), (1345, true, 12), (1346, true, 36), (1351, true, 9), (1352, true, 33), (1354, false, 6), (1358, true, 24), (1360, false, 24), (1363, true, 12), (1364, true, 36), (1368, true, 12), (1369, true, 36), (1373, true, 12), (1374, true, 36), (1378, true, 12), (1379, true, 36), (1381, false, 24), (1388, true, 12), (1389, true, 36), (1393, true, 12), (1394, true, 36), (1398, true, 12), (1399, true, 36), (1403, true, 12), (1404, true, 36), (1408, true, 12), (1409, true, 36), (1414, true, 24), (1416, false, 24), (1420, true, 24), (1422, false, 24), (1426, true, 24), (1428, false, 24), (1431, true, 12), (1432, true, 36), (1436, true, 12), (1437, true, 36), (1441, true, 12), (1442, true, 36), (1444, false, 12), (1447, true, 12), (1449, false, 12), (1453, true, 24), (1455, false, 24), (1458, true, 12), (1459, true, 36), (1463, true, 12), (1464, true, 36), (1468, true, 12), (1469, true, 36), (1474, false, 24), (1475, false, 1368), (1477, true, 12), (1478, true, 12), (1483, true, 6), (1487, false, 1668), (1488, false, 2508)]
    [(2661, false, 12), (2664, false, 12), (2669, false, 12), (2676, false, 12), (2678, false, 12), (2693, false, 12), (2696, false, 12), (2701, false, 12), (2728, false, 12), (2740, false, 12), (2742, false, 12), (2788, false, 24), (2789, false, 12), (2790, false, 24), (2792, false, 12), (2796, false, 12), (2798, false, 12), (2804, false, 12), (2806, false, 12), (2820, false, 24), (2821, false, 12), (2822, false, 24), (2824, false, 12), (2828, false, 12), (2830, false, 12), (2852, false, 12), (2854, false, 12)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 3 30 3 ++ [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t3Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t3Rows [⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (3, true, 2), (21, true, 4), (34, true, 2), (36, true, 2), (43, true, 2), (46, true, 4), (52, true, 6), (55, true, 4), (66, true, 2), (90, true, 2), (97, true, 2), (105, true, 2), (108, true, 2), (134, true, 2), (149, true, 2), (157, true, 2), (167, true, 2), (175, true, 2), (182, true, 2), (193, true, 2), (205, true, 2), (213, true, 2), (218, true, 2), (229, true, 2), (288, true, 1), (473, true, 4), (475, true, 4), (476, true, 4), (477, true, 2), (490, true, 2), (492, true, 2), (1487, false, 8), (1488, true, 2), (1489, false, 12)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
