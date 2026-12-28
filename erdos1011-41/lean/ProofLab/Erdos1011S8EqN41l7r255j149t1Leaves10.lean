import ProofLab.Erdos1011S8EqN41l7r255j149t1RowsEq
import ProofLab.Erdos1011S8EqLeaf

namespace ProofLab.Erdos1011N41

/- 자동 생성 (s8eq_leaf_emit.py): n41_l7_R255J149T1 잎 2개 (파트 10). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r255j149t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r255j149t1Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 630), (3, true, 6), (21, true, 26), (36, true, 20), (46, true, 630), (51, true, 20), (52, true, 630), (55, true, 6), (76, true, 10), (82, true, 10), (97, true, 10), (136, true, 6), (140, true, 604), (160, true, 20), (165, true, 6), (170, true, 20), (171, true, 14), (173, true, 6), (178, true, 2), (180, true, 14), (189, true, 6), (199, true, 604), (213, true, 604), (220, true, 604), (472, true, 10), (473, true, 624), (475, true, 604), (476, true, 26), (477, true, 20), (492, true, 6), (505, true, 34), (563, true, 10), (569, true, 10), (579, true, 10), (612, true, 570), (621, true, 10), (631, true, 10), (638, true, 570), (646, true, 570), (648, true, 570), (840, false, 570), (922, true, 10), (925, true, 10), (930, true, 10), (951, true, 10), (956, true, 10), (1092, true, 20), (1093, true, 40), (1097, true, 20), (1098, true, 40), (1102, true, 20), (1103, true, 40), (1107, true, 20), (1108, true, 40), (1112, true, 20), (1113, true, 40), (1117, true, 20), (1118, true, 40), (1122, true, 20), (1123, true, 40), (1127, true, 20), (1128, true, 40), (1132, true, 20), (1133, true, 40), (1137, true, 20), (1138, true, 40), (1142, true, 20), (1143, true, 40), (1147, true, 20), (1148, true, 40), (1152, true, 20), (1153, true, 40), (1157, true, 20), (1158, true, 40), (1162, true, 20), (1163, true, 40), (1167, true, 20), (1168, true, 40), (1172, true, 20), (1173, true, 40), (1177, true, 20), (1178, true, 40), (1182, true, 20), (1183, true, 40), (1187, true, 20), (1188, true, 40), (1192, true, 20), (1193, true, 40), (1197, true, 20), (1198, true, 40), (1202, true, 20), (1203, true, 40), (1207, true, 20), (1208, true, 40), (1212, true, 20), (1213, true, 40), (1217, true, 20), (1218, true, 40), (1222, true, 20), (1223, true, 40), (1227, true, 20), (1228, true, 40), (1232, true, 20), (1233, true, 40), (1237, true, 20), (1238, true, 40), (1242, true, 20), (1243, true, 40), (1247, true, 20), (1248, true, 40), (1252, true, 20), (1253, true, 40), (1257, true, 20), (1258, true, 40), (1262, true, 20), (1263, true, 40), (1267, true, 20), (1268, true, 40), (1272, true, 20), (1273, true, 40), (1277, true, 20), (1278, true, 40), (1282, true, 20), (1283, true, 40), (1287, true, 20), (1288, true, 40), (1290, false, 20), (1297, true, 20), (1298, true, 40), (1302, true, 20), (1303, true, 40), (1305, false, 10), (1307, true, 10), (1308, true, 20), (1312, true, 20), (1313, true, 40), (1317, true, 20), (1318, true, 40), (1322, true, 20), (1323, true, 40), (1327, true, 20), (1328, true, 40), (1332, true, 20), (1333, true, 40), (1337, true, 20), (1338, true, 40), (1342, true, 20), (1343, true, 40), (1347, true, 20), (1348, true, 40), (1352, true, 20), (1353, true, 40), (1357, true, 20), (1358, true, 40), (1362, true, 20), (1363, true, 40), (1367, true, 20), (1368, true, 40), (1372, true, 20), (1373, true, 40), (1375, false, 20), (1376, false, 1140), (1379, true, 10), (1381, true, 10), (1385, true, 5), (1389, true, 624), (1390, true, 624), (1391, true, 20), (1392, true, 20), (1393, false, 2422)]
    [(2661, false, 10), (2664, false, 10), (2669, false, 10), (2676, false, 10), (2678, false, 10), (2693, false, 10), (2696, false, 10), (2701, false, 10), (2728, false, 10), (2740, false, 10), (2742, false, 10), (2788, false, 20), (2789, false, 10), (2790, false, 10), (2792, false, 10), (2796, false, 20), (2797, false, 10), (2798, false, 10), (2804, false, 10), (2820, false, 10), (2828, false, 10), (2852, false, 20), (2854, false, 10), (2856, false, 10), (2860, false, 20), (2862, false, 10), (2868, false, 10)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqN41l7r255j149t1_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 39 13 255 149 1 29 2 ++ [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqN41l7r255j149t1Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqN41l7r255j149t1Rows [⟨[(5, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 10), (21, true, 4), (23, true, 2), (36, true, 2), (46, true, 8), (52, true, 8), (93, true, 2), (139, true, 6), (159, true, 2), (170, true, 8), (186, true, 2), (189, true, 2), (197, true, 8), (212, true, 4), (214, true, 2), (218, true, 6), (288, true, 1), (472, true, 4), (473, true, 10), (475, true, 10), (476, true, 4), (477, true, 2), (481, true, 2), (505, true, 6), (1388, false, 2), (1389, true, 10), (1390, true, 8), (1391, true, 2), (1392, true, 2), (1393, true, 2), (1394, false, 26)]
    [] (by decide +kernel) x
    hrows hbounds hidx


end ProofLab.Erdos1011N41
