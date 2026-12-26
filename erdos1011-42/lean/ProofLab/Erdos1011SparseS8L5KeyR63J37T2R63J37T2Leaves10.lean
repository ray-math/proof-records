import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse10

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse10)
    (cert := [(0, true, 36), (1, true, 18), (3, true, 54), (7, true, 36), (8, true, 18), (9, true, 2), (12, true, 18), (13, true, 18), (16, true, 2), (22, true, 2), (24, true, 2), (26, true, 20), (32, true, 36), (33, true, 2), (35, true, 18), (36, true, 122), (42, true, 2), (43, true, 2), (44, true, 8), (45, true, 12), (49, true, 104), (53, true, 18), (55, true, 2), (56, true, 20), (59, true, 36), (60, true, 36), (64, true, 36), (65, true, 36), (66, true, 158), (71, true, 2), (73, true, 20), (76, true, 14), (77, true, 6), (80, true, 38), (85, true, 2), (90, true, 16), (91, true, 2), (94, true, 2), (99, true, 2), (100, true, 7), (101, true, 52), (102, true, 36), (103, true, 18), (105, true, 54), (117, true, 18), (119, true, 18), (120, true, 18), (124, true, 18), (127, true, 18), (130, true, 54), (132, true, 36), (133, false, 106), (135, true, 212), (136, true, 140)])
    (bcert := [(1188, false, 36), (1189, false, 36), (1190, false, 36), (1192, false, 36), (1193, false, 18), (1196, false, 36), (1197, false, 18), (1198, false, 36), (1204, false, 36), (1206, false, 36), (1208, false, 36), (1220, false, 36), (1221, false, 36), (1222, false, 18), (1224, false, 18), (1225, false, 18), (1228, false, 18), (1229, false, 18), (1230, false, 18), (1236, false, 18), (1240, false, 18), (1252, false, 36), (1253, false, 36), (1254, false, 36), (1256, false, 36), (1257, false, 18), (1260, false, 36), (1261, false, 18), (1262, false, 36), (1268, false, 36), (1270, false, 36), (1272, false, 36), (1284, false, 36), (1285, false, 36), (1286, false, 18), (1288, false, 18), (1289, false, 18), (1292, false, 18), (1293, false, 18), (1294, false, 18), (1300, false, 18), (1304, false, 18), (1316, false, 18), (1317, false, 18), (1318, false, 18), (1320, false, 18), (1324, false, 18), (1326, false, 18), (1332, false, 18), (1334, false, 18), (1336, false, 18), (1348, false, 18), (1349, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse10)
    (cert := [(0, true, 2), (2, true, 1), (3, true, 2), (4, true, 13), (6, true, 2), (7, true, 2), (8, true, 2), (15, true, 1), (17, true, 1), (19, true, 1), (23, true, 11), (27, true, 2), (32, true, 18), (34, true, 1), (39, true, 1), (45, true, 2), (50, true, 2), (51, true, 2), (52, true, 16), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 17), (63, true, 2), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 2), (74, true, 2), (78, true, 2), (82, true, 4), (84, true, 1), (93, true, 1), (96, true, 1), (101, true, 2), (102, true, 13), (103, true, 1), (130, true, 16), (132, true, 17), (133, true, 4), (134, false, 19), (135, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse10)
    (cert := [(0, true, 225), (3, true, 290), (5, true, 40), (7, true, 185), (8, true, 120), (10, true, 40), (12, true, 50), (13, true, 80), (15, true, 75), (17, true, 75), (18, true, 30), (19, true, 75), (20, true, 95), (24, true, 265), (25, true, 290), (26, true, 24), (29, true, 65), (32, true, 770), (34, true, 75), (37, true, 30), (39, true, 75), (40, true, 30), (45, true, 24), (50, true, 226), (51, true, 120), (52, true, 575), (58, true, 24), (59, true, 45), (60, true, 150), (61, true, 695), (62, true, 40), (63, true, 150), (64, true, 85), (65, true, 110), (68, true, 215), (75, true, 24), (79, true, 24), (81, true, 96), (83, true, 48), (84, true, 40), (88, true, 65), (95, true, 15), (97, true, 24), (98, true, 21), (101, true, 250), (102, true, 265), (103, true, 120), (105, true, 130), (106, true, 65), (107, true, 65), (112, true, 40), (113, true, 65), (115, true, 40), (117, true, 65), (119, true, 65), (121, true, 40), (122, true, 65), (126, true, 25), (129, true, 40), (130, true, 695), (132, true, 695), (133, true, 346), (134, false, 770), (135, true, 555)])
    (bcert := [(1188, false, 65), (1189, false, 65), (1190, false, 65), (1192, false, 65), (1193, false, 65), (1196, false, 65), (1197, false, 25), (1198, false, 65), (1204, false, 65), (1208, false, 65), (1220, false, 65), (1221, false, 65), (1222, false, 65), (1224, false, 65), (1225, false, 65), (1228, false, 65), (1229, false, 25), (1230, false, 65), (1236, false, 65), (1240, false, 65), (1252, false, 130), (1253, false, 130), (1254, false, 130), (1256, false, 130), (1257, false, 65), (1260, false, 130), (1261, false, 65), (1262, false, 130), (1268, false, 130), (1270, false, 130), (1272, false, 90), (1284, false, 130), (1285, false, 90), (1286, false, 65), (1288, false, 105), (1289, false, 65), (1292, false, 65), (1293, false, 25), (1294, false, 65), (1300, false, 65), (1304, false, 65), (1316, false, 65), (1317, false, 25), (1320, false, 40), (1348, false, 65), (1349, false, 25), (1352, false, 40)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse10)
    (cert := [(0, true, 50), (3, true, 50), (7, true, 14), (10, true, 6), (11, true, 6), (12, true, 14), (13, true, 8), (14, true, 14), (15, true, 4), (17, true, 4), (19, true, 4), (21, true, 1), (27, true, 8), (28, true, 1), (30, true, 1), (31, true, 1), (32, true, 4), (34, true, 4), (38, true, 304), (41, true, 36), (45, true, 8), (46, true, 36), (47, true, 36), (48, true, 36), (50, true, 16), (51, true, 16), (53, true, 38), (54, true, 46), (57, true, 8), (59, true, 52), (60, true, 52), (61, true, 64), (63, true, 8), (65, true, 12), (69, true, 8), (70, true, 36), (72, true, 8), (77, true, 8), (82, true, 8), (83, true, 8), (84, true, 2), (86, true, 2), (87, true, 36), (89, true, 36), (92, true, 40), (96, true, 4), (101, true, 58), (102, true, 56), (103, true, 8), (104, true, 1), (105, true, 41), (108, true, 35), (109, true, 35), (110, true, 35), (111, true, 35), (114, true, 35), (116, true, 35), (117, true, 35), (118, true, 35), (120, true, 35), (123, true, 35), (125, true, 6), (128, true, 6), (130, true, 156), (133, true, 32), (134, true, 72), (135, false, 16), (136, false, 308)])
    (bcert := [(1188, false, 41), (1189, false, 41), (1190, false, 41), (1192, false, 41), (1193, false, 35), (1196, false, 41), (1197, false, 41), (1198, false, 41), (1204, false, 41), (1206, false, 41), (1220, false, 41), (1221, false, 35), (1222, false, 35), (1224, false, 41), (1225, false, 35), (1228, false, 41), (1229, false, 35), (1230, false, 35), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 6), (1262, false, 6), (1268, false, 6), (1270, false, 6), (1284, false, 6), (1288, false, 6), (1292, false, 6), (1316, false, 6), (1317, false, 6), (1318, false, 6), (1320, false, 6), (1324, false, 6), (1325, false, 6), (1326, false, 6), (1332, false, 6), (1334, false, 6), (1348, false, 6), (1352, false, 6), (1356, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

