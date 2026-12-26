import ProofLab.Erdos1011S8EqL7247RowsEq
import ProofLab.Erdos1011S8EqLeaf

/- 자동 생성 (s8eq_leaf_emit.py): l7_247 잎 7개 (파트 0). -/

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7247Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7247Rows [⟨[(16, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 12), (21, true, 1), (36, true, 10), (46, true, 1), (52, true, 3), (56, true, 3), (66, true, 6), (82, true, 4), (90, true, 6), (97, true, 8), (101, true, 4), (105, true, 6), (108, true, 8), (114, true, 9), (148, true, 1), (149, true, 1), (158, true, 4), (180, true, 1), (182, true, 1), (188, true, 1), (189, true, 1), (204, true, 11), (213, true, 1), (217, true, 6), (228, true, 11), (235, true, 1), (239, true, 1), (267, true, 2), (472, true, 10), (473, true, 8), (475, true, 12), (476, true, 10), (477, true, 1), (478, true, 1), (541, true, 5), (557, true, 5), (559, true, 3), (571, true, 2), (574, true, 5), (1487, false, 48)]
    [(102, false, 2), (132, false, 2), (164, false, 2), (1132, false, 5), (1133, false, 5), (1134, false, 5), (1164, false, 5), (1166, false, 5), (1196, false, 5), (1198, false, 5), (1260, false, 5), (1261, false, 5)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7247Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7247Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 3), (21, true, 1), (36, true, 3), (46, true, 2), (139, true, 1), (170, true, 3), (197, true, 2), (212, true, 1), (218, true, 1), (472, true, 3), (473, true, 3), (475, true, 3), (476, true, 3), (496, true, 1), (541, true, 1), (555, true, 1), (562, true, 1), (577, true, 1), (1487, true, 3), (1488, false, 7)]
    [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1261, false, 1)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7247Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7247Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (26, true, 2), (36, true, 8), (43, true, 2), (46, true, 4), (52, true, 2), (55, true, 6), (66, true, 2), (90, true, 2), (93, true, 2), (97, true, 2), (105, true, 2), (109, true, 2), (134, true, 2), (136, true, 2), (156, true, 2), (167, true, 4), (171, true, 2), (173, true, 4), (180, true, 4), (186, true, 2), (193, true, 6), (200, true, 2), (288, true, 1), (472, true, 8), (473, true, 4), (475, true, 4), (476, true, 4), (477, true, 2), (481, true, 2), (497, true, 4), (1487, true, 8), (1488, true, 6), (1489, false, 8), (1490, false, 20)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7247Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7247Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 126), (21, true, 4), (36, true, 122), (43, true, 4), (46, true, 122), (52, true, 8), (66, true, 4), (76, true, 2), (82, true, 2), (90, true, 4), (97, true, 6), (105, true, 4), (108, true, 4), (134, true, 4), (140, true, 114), (148, true, 4), (160, true, 4), (165, true, 4), (173, true, 4), (180, true, 6), (192, true, 6), (199, true, 116), (206, true, 4), (213, true, 118), (220, true, 118), (232, true, 4), (472, true, 120), (473, true, 122), (475, true, 118), (476, true, 118), (477, true, 4), (490, true, 4), (497, true, 4), (634, true, 2), (644, true, 2), (650, true, 2), (656, true, 2), (660, true, 4), (668, true, 2), (670, true, 2), (693, true, 114), (702, true, 2), (712, true, 2), (716, true, 2), (718, true, 2), (719, true, 114), (727, true, 114), (729, true, 114), (903, false, 114), (998, true, 2), (1003, true, 2), (1006, true, 2), (1009, true, 2), (1011, true, 4), (1015, true, 2), (1016, true, 2), (1032, true, 2), (1037, true, 2), (1039, true, 2), (1040, true, 2), (1110, false, 2), (1172, true, 4), (1173, true, 8), (1177, true, 4), (1178, true, 8), (1182, true, 4), (1183, true, 8), (1187, true, 4), (1188, true, 8), (1193, true, 4), (1199, true, 4), (1205, true, 4), (1210, true, 4), (1211, true, 8), (1215, true, 4), (1216, true, 8), (1220, true, 4), (1221, true, 8), (1225, true, 4), (1226, true, 8), (1230, true, 4), (1231, true, 8), (1235, true, 4), (1236, true, 8), (1240, true, 4), (1241, true, 8), (1245, true, 4), (1246, true, 8), (1250, true, 4), (1251, true, 8), (1255, true, 4), (1256, true, 8), (1261, true, 4), (1267, true, 4), (1273, true, 4), (1278, true, 4), (1279, true, 8), (1283, true, 4), (1284, true, 8), (1288, true, 4), (1289, true, 8), (1294, true, 4), (1300, true, 4), (1305, true, 4), (1306, true, 8), (1310, true, 4), (1311, true, 8), (1315, true, 4), (1316, true, 8), (1320, true, 4), (1321, true, 8), (1325, true, 4), (1326, true, 8), (1330, true, 4), (1331, true, 8), (1335, true, 4), (1336, true, 8), (1340, true, 4), (1341, true, 8), (1346, true, 4), (1352, true, 4), (1358, true, 4), (1363, true, 4), (1364, true, 8), (1368, true, 4), (1369, true, 8), (1373, true, 4), (1374, true, 8), (1378, true, 4), (1379, true, 8), (1381, false, 4), (1388, true, 4), (1389, true, 8), (1393, true, 4), (1394, true, 8), (1396, false, 2), (1398, true, 2), (1399, true, 4), (1403, true, 4), (1404, true, 8), (1408, true, 4), (1409, true, 8), (1414, true, 4), (1420, true, 4), (1426, true, 4), (1431, true, 4), (1432, true, 8), (1436, true, 4), (1437, true, 8), (1441, true, 4), (1442, true, 8), (1447, true, 4), (1453, true, 4), (1458, true, 4), (1459, true, 8), (1463, true, 4), (1464, true, 8), (1468, true, 4), (1469, true, 8), (1471, false, 4), (1474, false, 4), (1475, false, 228), (1479, true, 2), (1483, true, 1), (1487, true, 118), (1488, true, 8), (1489, false, 10), (1490, true, 4), (1491, false, 468)]
    [(2661, false, 2), (2664, false, 2), (2676, false, 2), (2678, false, 2), (2693, false, 2), (2696, false, 2), (2728, false, 2), (2740, false, 2), (2742, false, 2), (2788, false, 4), (2789, false, 2), (2790, false, 2), (2792, false, 2), (2796, false, 2), (2804, false, 2), (2820, false, 2), (2852, false, 4), (2854, false, 2), (2856, false, 2), (2860, false, 2), (2868, false, 2)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7247Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7247Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 4), (36, true, 4), (43, true, 2), (46, true, 2), (52, true, 2), (66, true, 2), (90, true, 2), (97, true, 2), (105, true, 2), (108, true, 2), (134, true, 1), (148, true, 1), (160, true, 2), (165, true, 1), (173, true, 1), (178, true, 1), (188, true, 1), (210, true, 1), (225, true, 1), (227, true, 1), (239, true, 1), (288, true, 1), (472, true, 4), (473, true, 2), (476, true, 2), (477, true, 2), (497, true, 1), (498, true, 1), (1487, true, 2), (1488, true, 3), (1489, false, 1), (1490, true, 3), (1491, true, 3)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7247Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7247Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 6), (26, true, 2), (36, true, 8), (38, true, 2), (46, true, 4), (52, true, 2), (55, true, 6), (66, true, 2), (90, true, 2), (93, true, 2), (97, true, 2), (105, true, 2), (108, true, 2), (134, true, 2), (136, true, 2), (156, true, 2), (167, true, 4), (171, true, 2), (175, true, 4), (182, true, 4), (186, true, 2), (193, true, 6), (200, true, 2), (288, true, 1), (472, true, 8), (473, true, 4), (475, true, 4), (476, true, 4), (477, true, 2), (481, true, 2), (497, true, 4), (1487, true, 6), (1488, true, 6), (1489, true, 2), (1490, false, 28)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011S8EqL7247_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (2 : Int) else 1))
    (hidx : ∀ r ∈ erdos1011S8EqRows 7 4 40 13 247 149 2 30 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011S8EqL7247Rows_eq] at hrows hidx
  exact erdos1011_s8eq_leaf_infeasible_rows erdos1011S8EqL7247Rows [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(25, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 2048), (3, true, 1712), (21, true, 344), (24, true, 672), (36, true, 4458), (46, true, 344), (52, true, 5828), (66, true, 2742), (75, true, 6), (90, true, 5484), (92, true, 1374), (97, true, 4116), (105, true, 5490), (107, true, 4116), (118, true, 1038), (134, true, 1032), (148, true, 2744), (156, true, 4116), (178, true, 1374), (185, true, 342), (188, true, 1710), (189, true, 1030), (192, true, 8), (199, true, 342), (206, true, 1712), (213, true, 1712), (220, true, 1712), (225, true, 1032), (227, true, 1372), (232, true, 1372), (235, true, 2406), (472, true, 5490), (473, true, 6170), (475, true, 7202), (476, true, 4458), (477, true, 4116), (490, true, 1712), (531, true, 1032), (644, true, 6), (656, true, 2742), (659, true, 342), (660, true, 1374), (668, true, 2748), (670, true, 1374), (676, true, 6), (702, true, 1374), (712, true, 1374), (715, true, 342), (716, true, 1374), (717, true, 342), (719, true, 342), (734, true, 1374), (873, false, 342), (1003, true, 6), (1009, true, 2742), (1011, true, 1374), (1015, true, 2748), (1016, true, 1374), (1019, true, 6), (1032, true, 1374), (1037, true, 1374), (1039, true, 1374), (1048, true, 1374), (1110, false, 1374), (1172, true, 4116), (1173, true, 8232), (1177, true, 4116), (1178, true, 8232), (1182, true, 4116), (1183, true, 8232), (1187, true, 4116), (1188, true, 8232), (1193, true, 4116), (1199, true, 4116), (1205, true, 4116), (1210, true, 4116), (1211, true, 8232), (1215, true, 4116), (1216, true, 8232), (1220, true, 4116), (1221, true, 8232), (1225, true, 4116), (1226, true, 8232), (1230, true, 4116), (1231, true, 8232), (1235, true, 4116), (1236, true, 8232), (1240, true, 4116), (1241, true, 8232), (1245, true, 4116), (1246, true, 8232), (1250, true, 4116), (1251, true, 8232), (1255, true, 4116), (1256, true, 8232), (1261, true, 4116), (1267, true, 4116), (1273, true, 4116), (1278, true, 4116), (1279, true, 8232), (1283, true, 4116), (1284, true, 8232), (1288, true, 4116), (1289, true, 8232), (1294, true, 4116), (1300, true, 4116), (1305, true, 4116), (1306, true, 8232), (1310, true, 4116), (1311, true, 8232), (1315, true, 4116), (1316, true, 8232), (1320, true, 4116), (1321, true, 8232), (1325, true, 4116), (1326, true, 8232), (1330, true, 4116), (1331, true, 8232), (1335, true, 4116), (1336, true, 8232), (1340, true, 4116), (1341, true, 8232), (1346, true, 4116), (1352, true, 4116), (1358, true, 4116), (1363, true, 4116), (1364, true, 8232), (1368, true, 4116), (1369, true, 8232), (1373, true, 4116), (1374, true, 8232), (1378, true, 4116), (1379, true, 8232), (1381, false, 4116), (1388, true, 4116), (1389, true, 8232), (1393, true, 4116), (1394, true, 8232), (1396, false, 6), (1398, true, 4110), (1399, true, 8220), (1403, true, 4116), (1404, true, 8232), (1408, true, 4116), (1409, true, 8232), (1414, true, 4116), (1420, true, 4116), (1426, true, 4116), (1431, true, 4116), (1432, true, 8232), (1436, true, 4116), (1437, true, 8232), (1441, true, 4116), (1442, true, 8232), (1447, true, 4116), (1453, true, 4116), (1458, true, 4116), (1459, true, 8232), (1463, true, 4116), (1464, true, 8232), (1468, true, 4116), (1469, true, 8232), (1471, false, 4116), (1474, false, 4116), (1475, false, 234612), (1477, true, 2742), (1483, true, 1371), (1487, true, 4818), (1488, true, 4116), (1489, true, 5148), (1490, true, 5148)]
    [(2661, false, 2742), (2662, false, 1374), (2664, false, 2742), (2665, false, 1368), (2669, false, 1368), (2676, false, 2742), (2677, false, 1368), (2678, false, 4116), (2680, false, 1368), (2692, true, 1368), (2693, false, 1374), (2696, false, 1374), (2724, true, 1374), (2728, false, 1368), (2740, false, 1368), (2742, false, 2742), (2788, false, 2748), (2789, false, 1374), (2790, false, 4116), (2792, false, 1374), (2796, false, 1374), (2798, false, 2742), (2804, false, 1374), (2806, false, 2742), (2820, false, 1374), (2822, false, 2742), (2830, false, 1368), (2852, false, 1374), (2854, false, 2742), (2862, false, 1368), (2870, false, 1368)] (by decide +kernel) x
    hrows hbounds hidx

