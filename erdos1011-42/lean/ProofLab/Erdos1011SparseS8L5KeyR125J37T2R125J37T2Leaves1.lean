import ProofLab.Erdos1011SparseS8L5KeyR125J37T2R125J37T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse1)
    (cert := [(0, true, 4), (1, true, 34), (2, true, 30), (3, true, 30), (4, true, 20), (6, true, 30), (7, true, 50), (10, true, 50), (11, true, 15), (15, true, 20), (16, true, 20), (17, true, 16), (20, true, 20), (26, true, 50), (27, true, 50), (35, true, 16), (38, true, 20), (41, true, 40), (42, true, 30), (44, true, 20), (45, true, 30), (46, true, 10), (47, true, 30), (48, true, 2), (49, true, 14), (50, true, 16), (52, true, 16), (53, true, 32), (54, true, 34), (61, true, 20), (66, true, 15), (68, true, 25), (69, true, 35), (71, true, 5), (75, true, 36), (80, true, 16), (81, true, 4), (83, true, 5), (84, true, 16), (85, true, 50), (86, true, 50), (106, false, 70), (108, true, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse1)
    (cert := [(0, true, 4), (7, true, 4), (10, true, 2), (13, true, 2), (14, true, 4), (15, true, 3), (16, true, 2), (18, true, 3), (19, true, 2), (20, true, 3), (21, true, 2), (23, true, 2), (24, true, 12), (25, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 19), (36, true, 3), (38, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 15), (47, true, 9), (48, true, 2), (49, true, 1), (50, true, 2), (51, true, 1), (52, true, 3), (54, true, 9), (60, true, 2), (61, true, 3), (62, true, 3), (63, true, 3), (64, true, 3), (66, true, 6), (70, true, 6), (73, true, 6), (79, true, 2), (80, true, 3), (84, true, 4), (85, true, 3), (86, true, 2), (87, true, 4), (93, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (105, true, 2), (107, false, 12), (108, false, 19), (109, false, 18)])
    (bcert := [(118, false, 1), (1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1166, false, 2), (1190, false, 2), (1198, false, 2), (1206, false, 2), (1222, false, 2), (1230, false, 2), (1252, false, 2), (1253, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1292, false, 2), (1316, false, 2), (1317, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1332, false, 2), (1348, false, 2), (1352, false, 2), (1356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse1)
    (cert := [(0, true, 12), (4, true, 4), (6, true, 20), (7, true, 20), (8, true, 12), (9, true, 2), (10, true, 12), (11, true, 4), (13, true, 8), (14, true, 6), (18, true, 18), (19, true, 8), (21, true, 8), (24, true, 20), (25, true, 8), (28, true, 8), (30, true, 8), (33, true, 80), (36, true, 18), (42, true, 18), (44, true, 6), (45, true, 12), (47, true, 6), (48, true, 12), (49, true, 6), (50, true, 12), (51, true, 6), (52, true, 18), (54, true, 36), (62, true, 20), (63, true, 20), (64, true, 20), (73, true, 18), (82, true, 9), (84, true, 12), (85, true, 2), (86, true, 12), (87, true, 8), (100, true, 8), (105, true, 8), (106, true, 42), (107, false, 20), (108, false, 80), (109, true, 6)])
    (bcert := [(1252, false, 8), (1253, false, 8), (1256, false, 8), (1260, false, 8), (1261, false, 8), (1268, false, 8), (1272, false, 8), (1284, false, 8), (1288, false, 8), (1292, false, 8), (1300, false, 8), (1304, false, 8), (1316, false, 8), (1317, false, 8), (1320, false, 8), (1324, false, 8), (1325, false, 8), (1332, false, 8), (1336, false, 8), (1348, false, 8), (1352, false, 8), (1356, false, 8), (1364, false, 8), (1368, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse1)
    (cert := [(0, true, 3), (5, true, 2), (6, true, 2), (7, true, 3), (8, true, 2), (10, true, 2), (11, true, 1), (12, true, 2), (15, true, 1), (16, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 7), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (34, true, 3), (37, true, 17), (39, true, 1), (42, true, 3), (44, true, 1), (45, true, 2), (47, true, 1), (50, true, 1), (55, true, 2), (56, true, 1), (57, true, 1), (58, true, 2), (59, true, 1), (61, true, 1), (62, true, 3), (63, true, 3), (64, true, 2), (65, true, 1), (67, true, 2), (69, true, 2), (72, true, 1), (74, true, 1), (76, true, 1), (77, true, 1), (78, true, 2), (79, true, 1), (81, true, 1), (84, true, 4), (85, true, 3), (86, true, 2), (87, true, 2), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 2), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (98, true, 2), (99, true, 1), (100, true, 1), (101, true, 1), (103, true, 1), (104, true, 1), (106, true, 5), (107, false, 7), (108, true, 3), (109, false, 18)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1190, false, 1), (1198, false, 1), (1206, false, 1), (1222, false, 1), (1252, false, 1), (1253, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1320, false, 1), (1324, false, 1), (1332, false, 1), (1336, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

