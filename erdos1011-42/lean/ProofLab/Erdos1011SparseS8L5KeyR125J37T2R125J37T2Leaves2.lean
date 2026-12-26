import ProofLab.Erdos1011SparseS8L5KeyR125J37T2R125J37T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse2)
    (cert := [(0, true, 12), (2, true, 16), (3, true, 6), (4, true, 16), (9, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (21, true, 10), (23, true, 42), (26, true, 4), (30, true, 4), (34, true, 4), (35, true, 10), (37, true, 10), (38, true, 28), (40, true, 14), (41, true, 2), (43, true, 2), (48, true, 2), (51, true, 2), (52, true, 4), (53, true, 2), (54, true, 2), (56, true, 16), (57, true, 16), (58, true, 42), (59, true, 26), (66, true, 10), (69, true, 1), (70, true, 12), (71, true, 16), (72, true, 2), (73, true, 20), (74, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (84, true, 4), (85, true, 72), (86, false, 42), (87, true, 28), (88, true, 14), (89, false, 26)])
    (bcert := [(1126, false, 10), (1134, false, 10), (1142, false, 10), (1158, false, 10), (1166, false, 10), (1190, false, 10), (1198, false, 10), (1206, false, 10), (1222, false, 10), (1230, false, 10), (1252, false, 10), (1253, false, 10), (1256, false, 10), (1257, false, 6), (1260, false, 10), (1261, false, 10), (1268, false, 10), (1284, false, 10), (1285, false, 6), (1288, false, 10), (1289, false, 6), (1292, false, 10), (1293, false, 6), (1316, false, 10), (1317, false, 10), (1320, false, 10), (1321, false, 6), (1324, false, 10), (1325, false, 10), (1332, false, 10), (1348, false, 10), (1349, false, 6), (1352, false, 10), (1353, false, 6), (1356, false, 10), (1357, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse2)
    (cert := [(0, true, 14), (2, true, 19), (3, true, 35), (6, true, 19), (9, true, 12), (12, true, 1), (13, true, 4), (14, true, 4), (16, true, 4), (20, true, 27), (23, true, 62), (26, true, 8), (28, true, 4), (30, true, 8), (34, true, 8), (35, true, 7), (37, true, 11), (38, true, 4), (39, true, 1), (40, true, 15), (41, true, 4), (44, true, 4), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 3), (49, true, 2), (50, true, 4), (51, true, 3), (56, true, 19), (57, true, 19), (58, true, 19), (60, true, 31), (64, true, 1), (66, true, 7), (68, true, 1), (69, true, 1), (70, true, 11), (71, true, 15), (72, true, 4), (73, true, 18), (74, true, 7), (77, true, 7), (78, true, 11), (79, true, 7), (80, true, 7), (82, true, 4), (84, true, 4), (85, true, 53), (86, false, 62), (87, true, 4), (88, true, 15), (89, true, 31), (90, false, 38)])
    (bcert := [(1126, false, 7), (1134, false, 7), (1142, false, 7), (1158, false, 7), (1166, false, 7), (1190, false, 7), (1198, false, 7), (1206, false, 7), (1222, false, 7), (1230, false, 7), (1252, false, 11), (1253, false, 11), (1256, false, 11), (1257, false, 7), (1260, false, 11), (1261, false, 11), (1268, false, 11), (1284, false, 11), (1285, false, 3), (1288, false, 7), (1289, false, 3), (1292, false, 11), (1293, false, 3), (1300, false, 4), (1316, false, 11), (1317, false, 11), (1320, false, 11), (1321, false, 7), (1324, false, 11), (1325, false, 11), (1332, false, 11), (1348, false, 11), (1349, false, 3), (1352, false, 7), (1353, false, 3), (1356, false, 11), (1357, false, 3), (1364, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse2)
    (cert := [(0, true, 55), (1, true, 22), (2, true, 57), (3, true, 36), (5, true, 36), (10, true, 7), (11, true, 7), (12, true, 9), (15, true, 7), (18, true, 14), (19, true, 14), (22, true, 64), (23, true, 120), (32, true, 28), (34, true, 28), (38, true, 36), (39, true, 9), (40, true, 21), (41, true, 43), (42, true, 7), (43, true, 14), (44, true, 29), (45, true, 9), (46, true, 9), (47, true, 9), (48, true, 27), (49, true, 18), (50, true, 1), (51, true, 27), (55, true, 7), (56, true, 29), (57, true, 64), (58, true, 29), (60, true, 36), (61, true, 14), (62, true, 14), (63, true, 28), (64, true, 16), (65, true, 28), (66, true, 28), (67, true, 7), (68, true, 2), (69, true, 9), (70, true, 64), (71, true, 64), (72, true, 36), (73, true, 56), (74, true, 28), (75, true, 28), (76, true, 28), (77, true, 28), (78, true, 28), (79, true, 28), (81, true, 28), (85, true, 79), (86, false, 120), (87, true, 36), (88, true, 14), (89, true, 36), (90, true, 64)])
    (bcert := [(1126, false, 28), (1134, false, 28), (1142, false, 28), (1158, false, 28), (1166, false, 28), (1190, false, 28), (1198, false, 28), (1206, false, 28), (1252, false, 28), (1253, false, 28), (1256, false, 28), (1257, false, 28), (1260, false, 28), (1261, false, 28), (1268, false, 28), (1284, false, 28), (1285, false, 28), (1288, false, 28), (1289, false, 28), (1292, false, 28), (1293, false, 28), (1316, false, 28), (1324, false, 28), (1332, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse2)
    (cert := [(0, true, 1), (2, true, 3), (3, true, 2), (4, true, 10), (5, true, 3), (7, true, 1), (8, true, 1), (14, true, 3), (17, true, 2), (21, true, 1), (24, true, 27), (25, true, 3), (27, true, 17), (29, true, 3), (31, true, 7), (33, true, 3), (36, true, 1), (56, true, 3), (57, true, 2), (58, true, 2), (70, true, 3), (71, true, 19), (73, true, 3), (78, true, 3), (83, true, 1), (84, true, 2), (85, true, 7), (86, true, 27), (87, false, 18), (88, false, 7), (89, false, 6)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1256, false, 3), (1257, false, 1), (1260, false, 3), (1261, false, 2), (1268, false, 3), (1272, false, 3), (1284, false, 3), (1285, false, 1), (1288, false, 3), (1289, false, 1), (1292, false, 3), (1300, false, 3), (1304, false, 3), (1316, false, 3), (1317, false, 2), (1320, false, 2), (1324, false, 3), (1325, false, 2), (1332, false, 3), (1336, false, 2), (1348, false, 3), (1352, false, 2), (1356, false, 3), (1364, false, 3), (1368, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

