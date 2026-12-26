import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse12

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse12)
    (cert := [(0, true, 1), (1, true, 2), (3, true, 1), (4, true, 2), (6, true, 2), (14, true, 7), (18, true, 1), (26, true, 1), (29, true, 1), (30, true, 1), (33, true, 8), (34, true, 1), (35, true, 2), (39, true, 1), (40, true, 1), (41, true, 7), (46, true, 1), (52, true, 1), (55, true, 1), (56, true, 1), (58, true, 1), (60, true, 1), (67, true, 1), (71, true, 1), (73, true, 11), (77, true, 2), (78, true, 9), (79, false, 7)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1220, false, 1), (1236, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1261, false, 1), (1262, false, 1), (1268, false, 1), (1284, false, 1), (1300, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1321, false, 1), (1324, false, 1), (1325, false, 1), (1326, false, 1), (1332, false, 1), (1348, false, 1), (1364, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse12)
    (cert := [(0, true, 4), (1, true, 30), (2, true, 1), (3, true, 8), (5, true, 3), (8, true, 8), (10, true, 1), (15, true, 23), (16, true, 3), (19, true, 19), (21, true, 3), (27, true, 3), (29, true, 26), (30, true, 7), (31, true, 12), (33, true, 30), (34, true, 8), (39, true, 7), (40, true, 4), (41, true, 27), (42, true, 5), (47, true, 4), (49, true, 1), (51, true, 11), (52, true, 6), (55, true, 6), (57, true, 3), (59, true, 3), (61, true, 4), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 3), (68, true, 1), (69, true, 4), (70, true, 1), (72, true, 3), (73, true, 38), (77, true, 45), (78, true, 43), (79, true, 23), (80, false, 3), (81, false, 19)])
    (bcert := [(1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 1), (1196, false, 5), (1197, false, 5), (1198, false, 5), (1204, false, 5), (1206, false, 1), (1208, false, 1), (1220, false, 5), (1221, false, 2), (1222, false, 5), (1224, false, 4), (1225, false, 1), (1228, false, 5), (1229, false, 2), (1230, false, 5), (1236, false, 1), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 1), (1260, false, 5), (1261, false, 5), (1262, false, 5), (1268, false, 5), (1270, false, 1), (1272, false, 1), (1284, false, 5), (1285, false, 2), (1286, false, 5), (1288, false, 4), (1289, false, 1), (1292, false, 5), (1293, false, 2), (1294, false, 5), (1300, false, 1), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1320, false, 4), (1324, false, 4), (1325, false, 4), (1326, false, 4), (1332, false, 4), (1348, false, 4), (1349, false, 1), (1350, false, 4), (1352, false, 3), (1356, false, 4), (1357, false, 1), (1358, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse12)
    (cert := [(0, true, 2), (1, true, 6), (3, true, 4), (5, true, 3), (9, true, 1), (10, true, 2), (15, true, 7), (16, true, 5), (20, true, 2), (25, true, 1), (29, true, 4), (30, true, 4), (31, true, 6), (33, true, 9), (34, true, 4), (39, true, 7), (40, true, 2), (41, true, 8), (42, true, 3), (45, true, 1), (51, true, 6), (52, true, 3), (55, true, 2), (56, true, 1), (58, true, 1), (60, true, 1), (66, true, 2), (69, true, 1), (71, true, 1), (72, true, 2), (73, true, 13), (77, true, 14), (78, true, 20), (79, true, 7), (80, false, 6), (81, true, 2)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1220, false, 2), (1222, false, 1), (1224, false, 2), (1228, false, 1), (1230, false, 1), (1236, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1286, false, 1), (1288, false, 2), (1292, false, 1), (1294, false, 1), (1300, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2), (1332, false, 2), (1348, false, 2), (1350, false, 1), (1352, false, 2), (1356, false, 1), (1358, false, 1), (1364, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse12)
    (cert := [(0, true, 18), (1, true, 21), (2, true, 17), (3, true, 21), (7, true, 1), (8, true, 1), (9, true, 1), (11, true, 3), (12, true, 72), (13, true, 18), (15, true, 18), (17, true, 18), (22, true, 3), (23, true, 3), (24, true, 18), (28, true, 3), (29, true, 18), (30, true, 18), (31, true, 21), (32, true, 18), (33, true, 18), (34, true, 18), (36, true, 6), (37, true, 12), (38, true, 3), (39, true, 21), (40, true, 21), (41, true, 93), (42, true, 21), (43, true, 18), (44, true, 36), (48, true, 3), (50, true, 9), (51, true, 21), (52, true, 90), (53, true, 18), (54, true, 3), (73, true, 18), (77, true, 39), (78, true, 138), (79, true, 18), (80, true, 18), (81, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

