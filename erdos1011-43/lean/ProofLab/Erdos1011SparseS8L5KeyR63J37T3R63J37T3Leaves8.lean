import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Sparse8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse8)
    (cert := [(0, true, 6), (2, true, 9), (4, true, 7), (5, true, 18), (7, true, 4), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 1), (13, true, 1), (15, true, 1), (17, true, 1), (18, true, 4), (19, true, 17), (21, true, 2), (23, true, 2), (24, true, 12), (28, true, 3), (31, true, 1), (32, true, 4), (33, true, 38), (35, true, 1), (37, true, 1), (38, true, 37), (39, true, 32), (43, true, 2), (46, true, 2), (47, true, 3), (49, true, 11), (50, true, 5), (51, true, 7), (52, true, 5), (53, true, 5), (54, true, 3), (57, true, 2), (59, true, 3), (62, true, 3), (64, true, 2), (66, true, 2), (68, true, 2), (70, true, 3), (71, true, 1), (73, true, 7), (74, true, 10), (75, true, 2), (77, true, 1), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (90, true, 2), (92, true, 2), (93, true, 2), (94, true, 11), (95, true, 12), (96, true, 4), (98, true, 37), (99, true, 7), (100, true, 21), (102, false, 12), (104, true, 37), (105, false, 32)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1196, false, 2), (1197, false, 2), (1204, false, 2), (1220, false, 2), (1224, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1332, false, 2), (1348, false, 2), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse8)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (12, true, 2), (13, true, 2), (15, true, 2), (18, true, 10), (19, true, 18), (20, true, 8), (31, true, 2), (32, true, 10), (33, true, 2), (35, true, 2), (40, true, 18), (41, true, 8), (42, true, 10), (49, true, 10), (51, true, 10), (52, true, 8), (53, true, 8), (54, true, 12), (57, true, 4), (59, true, 8), (60, true, 4), (63, true, 4), (64, true, 10), (71, true, 2), (72, true, 3), (73, true, 10), (74, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (99, true, 4), (100, true, 28), (101, false, 8), (105, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse8)
    (cert := [(19, true, 1), (24, true, 1), (29, true, 1), (30, true, 1), (100, true, 1), (102, false, 1), (103, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse8)
    (cert := [(0, true, 2874), (2, true, 3322), (4, true, 2660), (6, true, 310), (7, true, 310), (8, true, 42), (11, true, 532), (12, true, 434), (13, true, 434), (14, true, 620), (15, true, 434), (16, true, 448), (18, true, 2212), (19, true, 3322), (21, true, 620), (22, true, 42), (25, true, 2790), (26, true, 2192), (27, true, 490), (31, true, 434), (32, true, 2212), (33, true, 434), (34, true, 620), (35, true, 434), (36, true, 448), (38, true, 3322), (44, true, 620), (45, true, 42), (48, true, 490), (49, true, 3364), (50, true, 2702), (51, true, 532), (52, true, 1736), (53, true, 1736), (54, true, 1736), (55, true, 868), (56, true, 620), (58, true, 868), (59, true, 206), (60, true, 2398), (61, true, 1316), (65, true, 2170), (66, true, 620), (67, true, 42), (69, true, 490), (71, true, 434), (72, true, 651), (73, true, 2744), (74, true, 2254), (75, true, 2170), (76, true, 620), (77, true, 448), (78, true, 42), (80, true, 42), (81, true, 42), (83, true, 42), (84, true, 42), (86, true, 42), (87, true, 42), (89, true, 42), (90, true, 42), (91, true, 42), (94, true, 3364), (95, true, 3234), (96, true, 2212), (98, true, 3322), (99, true, 868), (100, true, 5534), (102, true, 4982)])
    (bcert := [(1188, false, 42), (1189, false, 42), (1190, false, 42), (1192, false, 42), (1193, false, 42), (1196, false, 42), (1204, false, 42), (1208, false, 42), (1220, false, 42), (1221, false, 42), (1224, false, 42), (1225, false, 42), (1236, false, 42), (1240, false, 42), (1252, false, 42), (1253, false, 42), (1254, false, 42), (1256, false, 42), (1257, false, 42), (1260, false, 42), (1268, false, 42), (1272, false, 42), (1284, false, 42), (1285, false, 42), (1288, false, 42), (1289, false, 42), (1300, false, 42), (1304, false, 42), (1316, false, 42), (1317, false, 42), (1318, false, 42), (1320, false, 42), (1321, false, 42), (1324, false, 42), (1332, false, 42), (1336, false, 42), (1348, false, 42), (1349, false, 42), (1352, false, 42), (1353, false, 42), (1364, false, 42), (1368, false, 42)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

