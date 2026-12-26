import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse9

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse9)
    (cert := [(2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (15, true, 6), (17, true, 6), (18, true, 2), (19, true, 6), (20, true, 2), (24, true, 10), (25, true, 10), (26, true, 10), (28, true, 10), (29, true, 34), (32, true, 6), (34, true, 2), (36, true, 6), (37, true, 2), (43, true, 10), (44, true, 10), (51, true, 16), (55, true, 4), (56, true, 4), (57, true, 2), (59, true, 12), (61, true, 4), (62, true, 4), (63, true, 8), (64, true, 12), (75, true, 10), (84, true, 1), (87, true, 4), (90, true, 10), (91, true, 10), (92, true, 10), (114, true, 10), (115, false, 40), (118, true, 20), (119, true, 30)])
    (bcert := [(300, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse9)
    (cert := [(0, true, 39), (1, true, 32), (3, true, 56), (5, true, 24), (6, true, 4), (7, true, 4), (8, true, 1), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 16), (15, true, 4), (16, true, 1), (17, true, 4), (19, true, 4), (21, true, 1), (23, true, 1), (24, true, 9), (28, true, 147), (30, true, 56), (31, true, 1), (32, true, 4), (35, true, 213), (38, true, 16), (39, true, 1), (40, true, 1), (41, true, 6), (42, true, 3), (46, true, 16), (47, true, 16), (48, true, 16), (49, true, 139), (50, true, 12), (52, true, 1), (54, true, 25), (55, true, 52), (56, true, 52), (57, true, 195), (58, true, 8), (62, true, 12), (65, true, 8), (67, true, 32), (68, true, 1), (70, true, 25), (71, true, 7), (73, true, 2), (74, true, 33), (76, true, 21), (78, true, 32), (81, true, 32), (83, true, 37), (85, true, 1), (86, true, 3), (90, true, 40), (91, true, 56), (92, true, 8), (93, true, 48), (95, true, 16), (97, true, 16), (98, true, 16), (99, true, 16), (100, true, 16), (101, true, 32), (102, true, 16), (103, true, 16), (104, true, 16), (105, true, 32), (106, true, 32), (107, true, 32), (108, true, 16), (109, true, 32), (110, true, 32), (112, true, 16), (113, true, 287), (114, true, 147), (115, true, 52), (116, false, 140), (117, false, 217)])
    (bcert := [(1188, false, 32), (1189, false, 32), (1190, false, 32), (1192, false, 32), (1193, false, 16), (1196, false, 32), (1197, false, 32), (1198, false, 32), (1204, false, 32), (1206, false, 32), (1220, false, 32), (1221, false, 16), (1222, false, 32), (1224, false, 32), (1225, false, 16), (1228, false, 32), (1229, false, 16), (1230, false, 32), (1252, false, 16), (1253, false, 16), (1254, false, 16), (1256, false, 16), (1260, false, 16), (1261, false, 16), (1262, false, 16), (1268, false, 16), (1270, false, 16), (1284, false, 16), (1286, false, 16), (1288, false, 16), (1292, false, 16), (1294, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse9)
    (cert := [(0, true, 80), (1, true, 96), (3, true, 112), (5, true, 48), (6, true, 16), (9, true, 2), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 32), (16, true, 2), (21, true, 2), (22, true, 2), (24, true, 18), (28, true, 318), (30, true, 112), (31, true, 2), (36, true, 274), (39, true, 2), (40, true, 2), (41, true, 6), (42, true, 12), (49, true, 302), (50, true, 16), (53, true, 2), (54, true, 50), (55, true, 112), (56, true, 112), (57, true, 672), (60, true, 258), (66, true, 64), (69, true, 2), (70, true, 50), (71, true, 14), (72, true, 4), (74, true, 66), (76, true, 34), (77, true, 64), (80, true, 64), (82, true, 66), (88, true, 1), (89, true, 7), (90, true, 80), (91, true, 110), (92, true, 16), (93, true, 128), (100, true, 32), (101, true, 64), (102, true, 32), (103, true, 32), (104, true, 32), (105, true, 64), (106, true, 64), (107, true, 64), (108, true, 64), (109, true, 64), (110, true, 64), (112, true, 32), (113, true, 880), (114, true, 318), (115, true, 112), (116, false, 304), (117, true, 274), (118, false, 274)])
    (bcert := [(1188, false, 64), (1189, false, 64), (1190, false, 64), (1192, false, 64), (1193, false, 32), (1196, false, 64), (1197, false, 64), (1198, false, 64), (1204, false, 64), (1206, false, 64), (1220, false, 64), (1221, false, 32), (1222, false, 64), (1224, false, 64), (1225, false, 32), (1228, false, 64), (1229, false, 32), (1230, false, 64), (1252, false, 64), (1253, false, 64), (1254, false, 64), (1256, false, 64), (1257, false, 32), (1260, false, 64), (1261, false, 64), (1262, false, 64), (1268, false, 64), (1270, false, 64), (1284, false, 64), (1285, false, 32), (1286, false, 64), (1288, false, 64), (1289, false, 32), (1292, false, 64), (1293, false, 32), (1294, false, 64)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse9)
    (cert := [(0, true, 2), (1, true, 4), (3, true, 5), (5, true, 3), (10, true, 3), (14, true, 2), (27, true, 1), (28, true, 18), (30, true, 4), (33, true, 5), (45, true, 1), (49, true, 13), (54, true, 2), (55, true, 4), (56, true, 9), (61, true, 1), (62, true, 1), (63, true, 18), (70, true, 2), (74, true, 2), (76, true, 3), (79, true, 1), (90, true, 2), (91, true, 5), (93, true, 5), (94, true, 1), (96, true, 1), (100, true, 2), (102, true, 2), (103, true, 2), (104, true, 3), (106, true, 1), (108, true, 2), (109, true, 2), (110, true, 1), (111, true, 1), (112, true, 3), (113, true, 13), (114, true, 18), (115, true, 4), (116, false, 13), (118, true, 20), (119, false, 5)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1196, false, 3), (1197, false, 2), (1198, false, 3), (1204, false, 3), (1206, false, 3), (1208, false, 2), (1220, false, 3), (1222, false, 2), (1224, false, 3), (1228, false, 2), (1230, false, 2), (1236, false, 2), (1238, false, 1), (1240, false, 2), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1261, false, 2), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 2), (1284, false, 3), (1286, false, 2), (1288, false, 3), (1292, false, 2), (1294, false, 2), (1300, false, 2), (1302, false, 1), (1304, false, 2), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1324, false, 1), (1326, false, 1), (1332, false, 1), (1334, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

