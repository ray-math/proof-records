import ProofLab.Erdos1011S8EqN41l7r255j149t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R255J149T1 잎 2개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r255j149t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r255j149t1Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 157), (21, true, 153), (24, true, 8), (33, true, 154), (36, true, 159), (46, true, 151), (52, true, 8), (66, true, 2), (75, true, 2), (82, true, 4), (87, true, 6), (90, true, 4), (93, true, 8), (97, true, 5), (101, true, 2), (105, true, 4), (108, true, 5), (114, true, 155), (134, true, 4), (148, true, 4), (149, true, 4), (159, true, 4), (165, true, 12), (173, true, 4), (175, true, 4), (178, true, 15), (189, true, 14), (204, true, 147), (212, true, 8), (213, true, 12), (214, true, 13), (217, true, 147), (228, true, 155), (239, true, 3), (472, true, 159), (473, true, 151), (475, true, 155), (476, true, 155), (477, true, 4), (478, true, 33), (495, true, 8), (540, true, 4), (563, true, 2), (569, true, 2), (573, true, 2), (575, true, 2), (579, true, 2), (587, true, 2), (589, true, 2), (594, true, 114), (621, true, 2), (631, true, 2), (635, true, 2), (642, true, 114), (648, true, 114), (652, true, 114), (653, true, 2), (786, false, 114), (922, true, 2), (925, true, 2), (927, true, 2), (928, true, 2), (930, true, 2), (934, true, 2), (935, true, 2), (951, true, 2), (956, true, 2), (958, true, 2), (967, true, 2), (1092, true, 4), (1093, true, 8), (1097, true, 4), (1098, true, 8), (1102, true, 4), (1103, true, 8), (1107, true, 4), (1108, true, 8), (1112, true, 4), (1113, true, 8), (1117, true, 4), (1118, true, 8), (1122, true, 4), (1123, true, 8), (1127, true, 4), (1128, true, 8), (1132, true, 4), (1133, true, 8), (1137, true, 4), (1138, true, 8), (1142, true, 4), (1143, true, 8), (1147, true, 4), (1148, true, 8), (1152, true, 4), (1153, true, 8), (1157, true, 4), (1158, true, 8), (1162, true, 4), (1163, true, 8), (1167, true, 4), (1168, true, 8), (1172, true, 4), (1173, true, 8), (1177, true, 4), (1178, true, 8), (1182, true, 4), (1183, true, 8), (1187, true, 4), (1188, true, 8), (1192, true, 4), (1193, true, 8), (1197, true, 4), (1198, true, 8), (1202, true, 4), (1203, true, 8), (1207, true, 4), (1208, true, 8), (1212, true, 4), (1213, true, 8), (1217, true, 4), (1218, true, 8), (1222, true, 4), (1223, true, 8), (1227, true, 4), (1228, true, 8), (1232, true, 4), (1233, true, 8), (1237, true, 4), (1238, true, 8), (1242, true, 4), (1243, true, 8), (1247, true, 4), (1248, true, 8), (1252, true, 4), (1253, true, 8), (1257, true, 4), (1258, true, 8), (1262, true, 4), (1263, true, 8), (1267, true, 4), (1268, true, 8), (1272, true, 4), (1273, true, 8), (1277, true, 4), (1278, true, 8), (1282, true, 4), (1283, true, 8), (1287, true, 4), (1288, true, 8), (1290, false, 4), (1297, true, 4), (1298, true, 8), (1302, true, 4), (1303, true, 8), (1307, true, 4), (1308, true, 8), (1312, true, 4), (1313, true, 8), (1317, true, 4), (1318, true, 8), (1322, true, 4), (1323, true, 8), (1327, true, 4), (1328, true, 8), (1332, true, 4), (1333, true, 8), (1337, true, 4), (1338, true, 8), (1342, true, 4), (1343, true, 8), (1347, true, 4), (1348, true, 8), (1350, false, 2), (1352, true, 2), (1353, true, 4), (1357, true, 4), (1358, true, 8), (1362, true, 4), (1363, true, 8), (1367, true, 4), (1368, true, 8), (1372, true, 4), (1373, true, 8), (1375, false, 4), (1376, false, 228), (1378, true, 2), (1382, true, 1), (1388, false, 51), (1389, false, 769)]
    [(102, false, 1), (108, false, 1), (132, false, 1), (164, false, 1), (2661, false, 2), (2664, false, 2), (2669, false, 2), (2676, false, 2), (2678, false, 2), (2692, true, 2), (2728, false, 2), (2740, false, 2), (2742, false, 2), (2788, false, 4), (2789, false, 2), (2790, false, 4), (2792, false, 2), (2796, false, 2), (2798, false, 2), (2804, false, 2), (2806, false, 2), (2820, false, 2), (2822, false, 2), (2852, false, 2), (2854, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r255j149t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r255j149t1Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 4), (21, true, 4), (30, true, 4), (46, true, 4), (52, true, 4), (134, true, 3), (148, true, 1), (165, true, 3), (173, true, 3), (178, true, 3), (188, true, 3), (206, true, 1), (214, true, 1), (221, true, 1), (227, true, 1), (473, true, 1), (475, true, 1), (476, true, 3), (490, true, 1), (492, true, 3), (1388, false, 6), (1390, false, 6), (1391, false, 3), (1392, false, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
