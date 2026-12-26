import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse11

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse11)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 4), (5, true, 2), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 4), (12, true, 2), (17, true, 4), (18, true, 40), (22, true, 2), (24, true, 4), (25, true, 14), (26, true, 14), (29, true, 2), (30, true, 16), (31, true, 16), (32, true, 56), (34, true, 38), (37, true, 10), (38, true, 2), (40, true, 2), (43, true, 4), (48, true, 10), (52, true, 10), (53, true, 10), (55, true, 1), (56, true, 16), (57, true, 16), (58, true, 2), (59, true, 22), (64, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (74, true, 10), (78, true, 2), (80, true, 2), (81, true, 86), (82, true, 4), (84, true, 4), (85, true, 26), (86, false, 4), (87, true, 40), (88, false, 40)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1190, false, 12), (1192, false, 12), (1193, false, 10), (1196, false, 12), (1197, false, 12), (1198, false, 12), (1204, false, 12), (1206, false, 12), (1220, false, 12), (1221, false, 10), (1222, false, 10), (1224, false, 12), (1225, false, 10), (1228, false, 12), (1229, false, 10), (1230, false, 10), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 10), (1260, false, 12), (1261, false, 12), (1262, false, 12), (1268, false, 12), (1270, false, 12), (1284, false, 12), (1285, false, 10), (1286, false, 10), (1288, false, 12), (1289, false, 10), (1292, false, 12), (1293, false, 10), (1294, false, 10), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2), (1332, false, 2), (1334, false, 2), (1348, false, 2), (1352, false, 2), (1356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse11)
    (cert := [(0, true, 1), (2, true, 2), (3, true, 1), (8, true, 2), (15, true, 1), (19, true, 5), (23, true, 1), (25, true, 1), (26, true, 6), (27, true, 2), (30, true, 1), (31, true, 1), (35, true, 1), (36, true, 6), (50, true, 1), (56, true, 2), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 1), (69, true, 1), (75, true, 1), (79, true, 1), (81, true, 2), (85, true, 9), (88, true, 7), (89, false, 5)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1324, false, 1), (1326, false, 1), (1332, false, 1), (1334, false, 1), (1336, false, 1), (1348, false, 1), (1349, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse11)
    (cert := [(0, true, 11), (2, true, 9), (3, true, 7), (4, true, 4), (5, true, 2), (6, true, 3), (9, true, 1), (10, true, 2), (11, true, 2), (17, true, 4), (18, true, 7), (20, true, 7), (21, true, 12), (22, true, 4), (24, true, 6), (25, true, 12), (27, true, 12), (28, true, 4), (30, true, 9), (31, true, 9), (35, true, 7), (39, true, 4), (41, true, 2), (42, true, 4), (43, true, 2), (46, true, 2), (55, true, 2), (56, true, 12), (57, true, 13), (58, true, 4), (59, true, 7), (66, true, 2), (71, true, 2), (72, true, 2), (74, true, 2), (77, true, 3), (79, true, 1), (80, true, 2), (81, true, 14), (82, true, 4), (84, true, 6), (85, true, 20), (86, false, 4), (87, true, 7), (88, true, 3), (89, true, 19), (90, false, 6)])
    (bcert := [(1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 2), (1196, false, 5), (1197, false, 2), (1198, false, 5), (1204, false, 5), (1206, false, 5), (1208, false, 3), (1220, false, 5), (1221, false, 3), (1222, false, 5), (1224, false, 4), (1225, false, 2), (1228, false, 2), (1230, false, 2), (1236, false, 2), (1238, false, 2), (1240, false, 2), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 2), (1260, false, 5), (1261, false, 2), (1262, false, 5), (1268, false, 5), (1270, false, 5), (1272, false, 3), (1284, false, 5), (1285, false, 3), (1286, false, 5), (1288, false, 4), (1289, false, 2), (1292, false, 2), (1294, false, 2), (1300, false, 2), (1302, false, 2), (1304, false, 2), (1316, false, 3), (1317, false, 3), (1318, false, 3), (1320, false, 3), (1324, false, 3), (1326, false, 3), (1332, false, 3), (1334, false, 3), (1336, false, 1), (1348, false, 3), (1349, false, 1), (1350, false, 3), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse11)
    (cert := [(0, true, 11), (1, true, 6), (2, true, 10), (3, true, 9), (4, true, 8), (6, true, 2), (9, true, 2), (12, true, 10), (13, true, 37), (14, true, 1), (16, true, 1), (17, true, 35), (18, true, 10), (20, true, 10), (21, true, 12), (22, true, 8), (24, true, 37), (25, true, 10), (27, true, 37), (29, true, 8), (30, true, 9), (31, true, 10), (33, true, 1), (35, true, 9), (38, true, 27), (40, true, 8), (44, true, 16), (45, true, 1), (46, true, 1), (47, true, 1), (49, true, 1), (51, true, 1), (54, true, 1), (55, true, 4), (56, true, 39), (57, true, 11), (58, true, 2), (59, true, 2), (60, true, 1), (61, true, 1), (63, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (73, true, 1), (76, true, 1), (77, true, 1), (79, true, 1), (81, true, 11), (82, true, 35), (84, true, 37), (85, true, 39), (86, false, 35), (87, true, 10), (88, true, 1), (89, true, 22), (90, true, 39)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1204, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1222, false, 1), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 1), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 1), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1288, false, 1), (1289, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1348, false, 1), (1349, false, 1), (1350, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

