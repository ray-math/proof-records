import ProofLab.Erdos1011LPV2S8L5Probe1R47J37T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l5 R47 J37 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t2_rows [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩]
    [(0, true, 62), (4, true, 15), (5, true, 31), (14, true, 31), (21, true, 62), (36, true, 31), (46, true, 31), (56, true, 13), (127, true, 31), (128, true, 13), (151, true, 16), (192, true, 139), (217, true, 44), (239, true, 16), (278, true, 16), (286, true, 3), (288, true, 41), (296, true, 16), (301, true, 31), (303, true, 13), (326, true, 62), (327, true, 18), (328, true, 8), (331, true, 16), (343, true, 16), (356, true, 15), (358, true, 1), (365, true, 60), (405, true, 1), (406, true, 15), (410, true, 31), (423, true, 31), (427, true, 29), (521, true, 16), (522, true, 6), (662, true, 62), (663, true, 62), (664, true, 31), (800, true, 93), (871, true, 31), (873, true, 31), (874, true, 31), (875, true, 31), (884, true, 31), (1011, false, 139), (1014, false, 16)]
    [(1140, false, 62), (1142, false, 62), (1144, false, 62), (1172, false, 62), (1174, false, 31), (1176, false, 62), (1188, false, 62), (1189, false, 62), (1190, false, 62), (1192, false, 62), (1193, false, 62), (1196, false, 62), (1197, false, 31), (1198, false, 62), (1204, false, 31), (1206, false, 31), (1208, false, 31), (1220, false, 62), (1221, false, 62), (1222, false, 31), (1224, false, 62), (1225, false, 62), (1228, false, 31), (1229, false, 31), (1230, false, 31), (1236, false, 31), (1240, false, 31), (1252, false, 62), (1253, false, 62), (1254, false, 62), (1256, false, 62), (1257, false, 62), (1260, false, 62), (1261, false, 31), (1262, false, 62), (1268, false, 31), (1270, false, 31), (1272, false, 31), (1284, false, 62), (1285, false, 62), (1286, false, 31), (1288, false, 62), (1289, false, 62), (1292, false, 31), (1293, false, 31), (1294, false, 31), (1300, false, 31), (1304, false, 31), (1316, false, 31), (1317, false, 31), (1318, false, 31), (1320, false, 31), (1321, false, 31), (1324, false, 31), (1326, false, 31), (1348, false, 31), (1349, false, 31), (1352, false, 31), (1353, false, 31)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t2_rows [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩]
    [(173, true, 1), (188, true, 1), (189, true, 1), (190, true, 1), (1013, false, 1), (1014, true, 3)]
    [] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t2_rows [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 59), (4, true, 24), (5, true, 43), (14, true, 36), (21, true, 52), (36, true, 36), (46, true, 8), (92, true, 7), (97, true, 2), (127, true, 17), (128, true, 19), (151, true, 12), (174, true, 28), (175, true, 59), (176, true, 36), (179, true, 9), (187, true, 12), (192, true, 134), (215, true, 26), (217, true, 10), (239, true, 12), (267, true, 9), (278, true, 12), (288, true, 36), (296, true, 12), (301, true, 36), (307, true, 7), (327, true, 49), (328, true, 23), (331, true, 12), (343, true, 12), (359, true, 12), (365, true, 48), (373, true, 7), (384, true, 7), (395, true, 7), (406, true, 12), (410, true, 16), (422, true, 12), (423, true, 36), (521, true, 12), (522, true, 6), (662, true, 59), (663, true, 59), (664, true, 36), (800, true, 30), (805, true, 2), (827, true, 9), (849, true, 9), (857, true, 7), (867, true, 7), (868, true, 7), (869, true, 7), (871, true, 16), (873, true, 16), (874, true, 7), (875, true, 7), (884, true, 16), (907, true, 7), (1011, false, 134), (1013, true, 123)]
    [(1140, false, 14), (1142, false, 14), (1144, false, 14), (1172, false, 14), (1176, false, 14), (1188, false, 23), (1189, false, 23), (1190, false, 23), (1192, false, 23), (1193, false, 23), (1196, false, 23), (1198, false, 23), (1204, false, 7), (1206, false, 7), (1208, false, 7), (1220, false, 23), (1221, false, 23), (1222, false, 7), (1224, false, 23), (1225, false, 23), (1236, false, 7), (1240, false, 7), (1252, false, 23), (1253, false, 23), (1254, false, 23), (1256, false, 23), (1257, false, 23), (1260, false, 23), (1262, false, 23), (1268, false, 7), (1270, false, 7), (1272, false, 7), (1284, false, 23), (1285, false, 23), (1286, false, 7), (1288, false, 23), (1289, false, 23), (1300, false, 7), (1304, false, 7), (1316, false, 16), (1317, false, 16), (1318, false, 16), (1320, false, 16), (1321, false, 16), (1324, false, 16), (1326, false, 16), (1348, false, 16), (1349, false, 16), (1352, false, 16), (1353, false, 16)] (by decide +kernel) x
    hrows hbounds hidx

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R47J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 47 37 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l5_R47J37t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l5_R47J37t2_rows [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩]
    [(0, true, 140), (4, true, 58), (5, true, 140), (14, true, 50), (21, true, 158), (23, true, 50), (36, true, 140), (86, true, 18), (97, true, 18), (127, true, 122), (151, true, 64), (156, true, 122), (157, true, 140), (158, true, 122), (160, true, 18), (179, true, 18), (188, true, 64), (192, true, 446), (217, true, 122), (239, true, 64), (248, true, 18), (267, true, 18), (278, true, 64), (288, true, 122), (296, true, 64), (302, true, 90), (303, true, 32), (324, true, 82), (326, true, 140), (327, true, 18), (328, true, 4), (331, true, 58), (332, true, 6), (343, true, 64), (356, true, 64), (365, true, 186), (380, true, 18), (402, true, 64), (410, true, 18), (423, true, 116), (424, true, 12), (428, true, 58), (520, true, 3), (521, true, 58), (662, true, 140), (663, true, 108), (664, true, 122), (800, true, 18), (805, true, 18), (824, true, 18), (827, true, 18), (846, true, 18), (849, true, 18), (868, true, 18), (871, true, 18), (873, true, 18), (884, true, 18), (1006, true, 18), (1011, false, 446), (1012, true, 384)]
    [(1188, false, 18), (1189, false, 18), (1190, false, 18), (1192, false, 18), (1196, false, 18), (1198, false, 18), (1220, false, 18), (1224, false, 18), (1252, false, 18), (1253, false, 18), (1254, false, 18), (1256, false, 18), (1260, false, 18), (1262, false, 18), (1284, false, 18), (1288, false, 18), (1316, false, 18), (1317, false, 18), (1318, false, 18), (1320, false, 18), (1324, false, 18), (1326, false, 18), (1348, false, 18), (1352, false, 18)] (by decide +kernel) x
    hrows hbounds hidx

