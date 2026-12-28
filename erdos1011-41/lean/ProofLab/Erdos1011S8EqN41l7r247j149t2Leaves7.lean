import ProofLab.Erdos1011S8EqN41l7r247j149t2RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R247J149T2 잎 2개 (파트 7). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 1), (21, true, 1), (36, true, 2), (46, true, 1), (170, true, 2), (197, true, 1), (472, true, 1), (473, true, 1), (475, true, 2), (476, true, 2), (541, true, 1), (555, true, 1), (577, true, 1), (615, true, 1), (1487, true, 2), (1488, true, 1), (1491, true, 1), (1492, false, 3)]
    [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1165, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r247j149t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (3 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 247 149 2 30 3 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r247j149t2Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r247j149t2Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (21, true, 230), (36, true, 234), (43, true, 122), (52, true, 122), (66, true, 2), (77, true, 2), (90, true, 4), (97, true, 4), (105, true, 4), (107, true, 4), (136, true, 114), (148, true, 118), (161, true, 2), (185, true, 114), (188, true, 4), (192, true, 110), (199, true, 114), (206, true, 4), (213, true, 118), (220, true, 118), (227, true, 118), (472, true, 4), (473, true, 122), (475, true, 118), (476, true, 116), (477, true, 4), (535, true, 4), (644, true, 2), (656, true, 2), (660, true, 2), (668, true, 2), (670, true, 2), (691, true, 114), (699, true, 114), (715, true, 114), (717, true, 114), (719, true, 114), (727, true, 114), (729, true, 114), (733, true, 114), (979, false, 114), (981, false, 114), (1003, true, 2), (1009, true, 2), (1011, true, 2), (1015, true, 2), (1016, true, 2), (1110, false, 2), (1172, true, 2), (1173, true, 6), (1177, true, 2), (1178, true, 6), (1182, true, 2), (1183, true, 6), (1187, true, 2), (1188, true, 6), (1193, true, 4), (1199, true, 4), (1205, true, 4), (1210, true, 2), (1211, true, 6), (1215, true, 2), (1216, true, 6), (1220, true, 2), (1221, true, 6), (1225, true, 2), (1226, true, 6), (1230, true, 2), (1231, true, 6), (1235, true, 2), (1236, true, 6), (1240, true, 2), (1241, true, 6), (1245, true, 2), (1246, true, 6), (1250, true, 2), (1251, true, 6), (1255, true, 2), (1256, true, 6), (1261, true, 4), (1267, true, 4), (1273, true, 4), (1278, true, 2), (1279, true, 6), (1283, true, 2), (1284, true, 6), (1288, true, 2), (1289, true, 6), (1294, true, 4), (1300, true, 4), (1305, true, 2), (1306, true, 6), (1310, true, 2), (1311, true, 6), (1315, true, 2), (1316, true, 6), (1320, true, 2), (1321, true, 6), (1325, true, 2), (1326, true, 6), (1330, true, 2), (1331, true, 6), (1335, true, 2), (1336, true, 6), (1340, true, 2), (1341, true, 6), (1346, true, 4), (1352, true, 4), (1358, true, 4), (1363, true, 2), (1364, true, 6), (1368, true, 2), (1369, true, 6), (1373, true, 2), (1374, true, 6), (1378, true, 2), (1379, true, 6), (1381, false, 4), (1388, true, 2), (1389, true, 6), (1393, true, 2), (1394, true, 6), (1396, false, 2), (1398, true, 1), (1399, true, 3), (1403, true, 2), (1404, true, 6), (1408, true, 2), (1409, true, 6), (1414, true, 4), (1420, true, 4), (1426, true, 4), (1431, true, 2), (1432, true, 6), (1434, false, 2), (1436, true, 1), (1437, true, 3), (1441, true, 2), (1442, true, 6), (1447, true, 4), (1453, true, 4), (1458, true, 2), (1459, true, 6), (1463, true, 2), (1464, true, 6), (1468, true, 2), (1469, true, 6), (1471, false, 4), (1474, false, 4), (1475, false, 228), (1483, true, 1), (1487, true, 118), (1488, true, 236), (1489, false, 118), (1490, true, 122), (1491, true, 114), (1492, true, 4), (1493, false, 232), (1494, false, 684)]
    [(2661, false, 2), (2662, false, 2), (2664, false, 2), (2676, false, 2), (2678, false, 4), (2693, false, 2), (2696, false, 2), (2728, false, 2), (2740, false, 2), (2742, false, 2), (2788, false, 6), (2789, false, 4), (2790, false, 4), (2792, false, 4), (2793, false, 2), (2796, false, 4), (2797, false, 2), (2798, false, 2), (2804, false, 4), (2805, false, 2), (2806, false, 2), (2808, false, 2), (2820, false, 4), (2821, false, 2), (2822, false, 2), (2824, false, 2), (2828, false, 2), (2852, false, 4), (2854, false, 2), (2856, false, 2), (2860, false, 2), (2868, false, 2)] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
