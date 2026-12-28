import ProofLab.Erdos1011S8EqN41l7r255j149t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R255J149T1 잎 2개 (파트 17). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r255j149t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r255j149t1Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 145), (21, true, 63), (23, true, 90), (36, true, 135), (46, true, 73), (52, true, 145), (55, true, 39), (66, true, 72), (82, true, 102), (90, true, 72), (97, true, 123), (101, true, 72), (105, true, 42), (109, true, 93), (134, true, 45), (139, true, 35), (140, true, 20), (158, true, 90), (169, true, 100), (182, true, 51), (185, true, 45), (188, true, 45), (196, true, 100), (213, true, 25), (214, true, 30), (218, true, 55), (239, true, 21), (472, true, 90), (473, true, 55), (475, true, 190), (476, true, 135), (477, true, 90), (505, true, 55), (534, true, 45), (553, true, 30), (569, true, 60), (575, true, 30), (579, true, 60), (583, true, 30), (589, true, 30), (621, true, 30), (631, true, 30), (917, true, 30), (925, true, 60), (928, true, 30), (930, true, 60), (932, true, 30), (935, true, 30), (951, true, 30), (956, true, 30), (1092, true, 90), (1093, true, 180), (1097, true, 90), (1098, true, 180), (1102, true, 90), (1103, true, 180), (1107, true, 90), (1108, true, 180), (1112, true, 90), (1113, true, 180), (1117, true, 90), (1118, true, 180), (1122, true, 90), (1123, true, 180), (1127, true, 90), (1128, true, 180), (1132, true, 90), (1133, true, 180), (1137, true, 90), (1138, true, 180), (1142, true, 90), (1143, true, 180), (1147, true, 90), (1148, true, 180), (1152, true, 90), (1153, true, 180), (1157, true, 90), (1158, true, 180), (1162, true, 90), (1163, true, 180), (1167, true, 90), (1168, true, 180), (1172, true, 90), (1173, true, 180), (1177, true, 90), (1178, true, 180), (1182, true, 90), (1183, true, 180), (1187, true, 90), (1188, true, 180), (1192, true, 90), (1193, true, 180), (1197, true, 90), (1198, true, 180), (1202, true, 90), (1203, true, 180), (1207, true, 90), (1208, true, 180), (1212, true, 90), (1213, true, 180), (1217, true, 90), (1218, true, 180), (1222, true, 90), (1223, true, 180), (1227, true, 90), (1228, true, 180), (1232, true, 90), (1233, true, 180), (1237, true, 90), (1238, true, 180), (1242, true, 90), (1243, true, 180), (1247, true, 90), (1248, true, 180), (1252, true, 90), (1253, true, 180), (1257, true, 90), (1258, true, 180), (1262, true, 90), (1263, true, 180), (1267, true, 90), (1268, true, 180), (1272, true, 90), (1273, true, 180), (1277, true, 90), (1278, true, 180), (1282, true, 90), (1283, true, 180), (1287, true, 90), (1288, true, 180), (1290, false, 90), (1297, true, 90), (1298, true, 180), (1302, true, 90), (1303, true, 180), (1307, true, 90), (1308, true, 180), (1312, true, 90), (1313, true, 180), (1317, true, 90), (1318, true, 180), (1322, true, 90), (1323, true, 180), (1327, true, 90), (1328, true, 180), (1332, true, 90), (1333, true, 180), (1337, true, 90), (1338, true, 180), (1342, true, 90), (1343, true, 180), (1347, true, 90), (1348, true, 180), (1352, true, 90), (1353, true, 180), (1357, true, 90), (1358, true, 180), (1362, true, 90), (1363, true, 180), (1367, true, 90), (1368, true, 180), (1372, true, 90), (1373, true, 180), (1375, false, 90), (1376, false, 5130), (1379, true, 30), (1381, true, 30), (1382, true, 21), (1385, true, 9), (1388, true, 135), (1389, true, 145), (1390, true, 118), (1391, false, 425), (1392, true, 90)]
    [(102, false, 21), (108, false, 21), (132, false, 21), (164, false, 21), (2661, false, 60), (2662, true, 30), (2664, false, 60), (2665, false, 30), (2669, false, 60), (2676, false, 60), (2677, false, 30), (2678, false, 30), (2680, false, 30), (2692, true, 30), (2693, false, 30), (2696, false, 30), (2701, false, 30), (2728, false, 60), (2740, false, 60), (2742, false, 30), (2744, false, 30), (2788, false, 60), (2789, false, 30), (2790, false, 30), (2792, false, 30), (2796, false, 60), (2797, false, 30), (2798, false, 30), (2804, false, 30), (2820, false, 30), (2828, false, 30), (2852, false, 60), (2854, false, 30), (2856, false, 30), (2860, false, 60), (2862, false, 30), (2868, false, 30)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r255j149t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r255j149t1Rows [⟨[(5, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 22), (21, true, 18), (36, true, 6), (43, true, 6), (46, true, 22), (52, true, 22), (55, true, 18), (134, true, 6), (136, true, 6), (139, true, 4), (158, true, 6), (167, true, 12), (171, true, 4), (175, true, 12), (182, true, 12), (193, true, 12), (200, true, 4), (212, true, 4), (218, true, 2), (219, true, 2), (288, true, 3), (472, true, 6), (473, true, 4), (475, true, 10), (476, true, 18), (477, true, 6), (492, true, 12), (505, true, 4), (1388, true, 6), (1389, true, 10), (1390, true, 10), (1391, true, 18), (1392, false, 68)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
