import ProofLab.Erdos1011SparseS8L5KeyR125J37T2R125J37T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse3)
    (cert := [(4, true, 1), (6, true, 1), (9, true, 1), (24, true, 1), (25, true, 1), (43, true, 4), (60, true, 1), (65, true, 1), (70, true, 1), (78, true, 1), (85, true, 1), (89, true, 2), (93, true, 1), (95, true, 1), (99, true, 1), (101, true, 1), (102, true, 1), (107, true, 1), (110, true, 1), (114, true, 2), (115, false, 4)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1166, false, 1), (1190, false, 1), (1198, false, 1), (1222, false, 1), (1230, false, 1), (1252, false, 1), (1253, false, 1), (1256, false, 1), (1260, false, 1), (1261, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1292, false, 1), (1293, false, 1), (1316, false, 1), (1317, false, 1), (1324, false, 1), (1325, false, 1), (1348, false, 1), (1349, false, 1), (1356, false, 1), (1357, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse3)
    (cert := [(1, true, 10), (2, true, 20), (4, true, 27), (6, true, 38), (7, true, 45), (8, true, 30), (12, true, 2), (13, true, 2), (14, true, 15), (19, true, 2), (22, true, 5), (24, true, 38), (25, true, 90), (26, true, 42), (29, true, 10), (34, true, 5), (36, true, 5), (39, true, 15), (41, true, 2), (42, true, 32), (44, true, 35), (45, true, 32), (49, true, 15), (50, true, 16), (53, true, 15), (54, true, 15), (55, true, 30), (56, true, 5), (58, true, 9), (63, true, 2), (64, true, 29), (65, true, 42), (66, true, 28), (68, true, 4), (69, true, 12), (72, true, 5), (73, true, 17), (75, true, 5), (77, true, 13), (81, true, 2), (84, true, 13), (85, true, 43), (86, true, 77), (87, true, 30), (89, true, 26), (90, true, 1), (91, true, 5), (93, true, 9), (95, true, 8), (96, true, 5), (97, true, 5), (99, true, 13), (101, true, 13), (102, true, 13), (104, true, 1), (106, true, 4), (107, true, 8), (110, true, 67), (112, false, 42), (113, false, 10), (114, true, 128), (115, true, 33)])
    (bcert := [(1126, false, 13), (1134, false, 13), (1142, false, 13), (1158, false, 13), (1166, false, 9), (1174, false, 4), (1190, false, 13), (1198, false, 13), (1206, false, 5), (1222, false, 9), (1230, false, 9), (1252, false, 13), (1253, false, 13), (1256, false, 13), (1257, false, 5), (1260, false, 13), (1261, false, 8), (1268, false, 13), (1272, false, 13), (1284, false, 13), (1285, false, 13), (1288, false, 5), (1289, false, 5), (1292, false, 8), (1293, false, 8), (1300, false, 5), (1304, false, 5), (1316, false, 13), (1317, false, 8), (1324, false, 13), (1325, false, 8), (1332, false, 5), (1348, false, 8), (1349, false, 8), (1356, false, 8), (1357, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse3)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 4), (6, true, 3), (11, true, 2), (14, true, 1), (15, true, 3), (18, true, 1), (20, true, 1), (22, true, 1), (26, true, 1), (27, true, 1), (30, true, 3), (31, true, 4), (32, true, 4), (34, true, 1), (36, true, 2), (37, true, 20), (40, true, 4), (42, true, 4), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 3), (51, true, 1), (52, true, 4), (55, true, 8), (59, true, 1), (61, true, 1), (64, true, 4), (65, true, 4), (66, true, 4), (74, true, 4), (77, true, 1), (79, true, 1), (83, true, 2), (86, true, 3), (89, true, 2), (93, true, 1), (94, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (102, true, 1), (105, true, 1), (108, true, 1), (110, true, 8), (112, false, 2), (113, true, 11), (114, false, 20)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1166, false, 1), (1190, false, 1), (1198, false, 1), (1206, false, 1), (1222, false, 1), (1230, false, 1), (1252, false, 1), (1253, false, 1), (1256, false, 1), (1260, false, 1), (1261, false, 1), (1268, false, 1), (1284, false, 1), (1285, false, 1), (1292, false, 1), (1293, false, 1), (1316, false, 1), (1317, false, 1), (1320, false, 1), (1324, false, 1), (1325, false, 1), (1332, false, 1), (1348, false, 1), (1349, false, 1), (1356, false, 1), (1357, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse3)
    (cert := [(0, true, 15), (4, true, 16), (5, true, 4), (6, true, 13), (10, true, 8), (12, true, 4), (13, true, 4), (16, true, 4), (17, true, 2), (19, true, 4), (20, true, 4), (21, true, 1), (22, true, 7), (23, true, 25), (24, true, 4), (26, true, 17), (28, true, 5), (30, true, 8), (31, true, 16), (33, true, 4), (34, true, 8), (35, true, 2), (36, true, 8), (38, true, 8), (41, true, 4), (42, true, 12), (43, true, 52), (46, true, 12), (47, true, 2), (54, true, 8), (57, true, 3), (60, true, 8), (62, true, 3), (63, true, 4), (64, true, 16), (65, true, 20), (66, true, 16), (67, true, 4), (68, true, 4), (70, true, 8), (71, true, 2), (73, true, 4), (76, true, 3), (78, true, 8), (80, true, 3), (82, true, 4), (85, true, 16), (86, true, 36), (87, true, 8), (88, true, 2), (89, true, 11), (92, true, 1), (93, true, 6), (94, true, 1), (98, true, 1), (99, true, 6), (100, true, 1), (101, true, 5), (102, true, 6), (103, true, 5), (108, true, 1), (109, true, 4), (110, true, 40), (111, true, 25), (112, false, 18), (113, true, 24), (114, true, 8), (115, false, 56)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1166, false, 6), (1190, false, 6), (1198, false, 6), (1206, false, 6), (1222, false, 6), (1230, false, 6), (1252, false, 5), (1253, false, 5), (1256, false, 5), (1260, false, 5), (1261, false, 5), (1268, false, 5), (1284, false, 5), (1285, false, 1), (1288, false, 4), (1292, false, 5), (1293, false, 1), (1316, false, 5), (1317, false, 5), (1320, false, 5), (1324, false, 5), (1325, false, 5), (1332, false, 5), (1348, false, 5), (1349, false, 1), (1352, false, 4), (1356, false, 5), (1357, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

