import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Sparse5

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse5)
    (cert := [(0, true, 18), (1, true, 8), (2, true, 12), (3, true, 32), (6, true, 4), (8, true, 32), (9, true, 28), (12, true, 2), (16, true, 10), (17, true, 10), (19, true, 10), (20, true, 2), (22, true, 2), (23, true, 30), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 10), (31, true, 30), (32, true, 10), (35, true, 10), (36, true, 2), (38, true, 134), (40, true, 2), (41, true, 30), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 12), (52, true, 32), (53, true, 32), (56, true, 20), (57, true, 20), (58, true, 30), (59, true, 20), (60, true, 20), (63, true, 20), (65, true, 20), (66, true, 20), (68, true, 22), (73, true, 30), (74, true, 2), (77, true, 30), (80, true, 60), (81, true, 2), (82, true, 12), (84, true, 2), (86, true, 2), (89, true, 10), (90, true, 10), (93, true, 5), (94, true, 22), (95, true, 32), (96, true, 30), (99, true, 2), (110, true, 12), (111, true, 64), (112, true, 30), (114, false, 134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse5)
    (cert := [(0, true, 16), (3, true, 16), (4, true, 10), (5, true, 14), (6, true, 2), (7, true, 2), (8, true, 14), (9, true, 14), (12, true, 2), (16, true, 7), (17, true, 7), (18, true, 2), (19, true, 7), (26, true, 2), (30, true, 39), (31, true, 14), (32, true, 7), (33, true, 2), (35, true, 7), (39, true, 16), (46, true, 2), (51, true, 31), (52, true, 14), (53, true, 14), (54, true, 25), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 2), (63, true, 14), (65, true, 9), (66, true, 9), (67, true, 3), (68, true, 12), (69, true, 2), (79, true, 14), (82, true, 2), (92, true, 7), (94, true, 14), (95, true, 4), (96, true, 14), (98, true, 2), (110, true, 31), (111, true, 28), (112, true, 14), (113, true, 32), (114, true, 16), (115, false, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse5)
    (cert := [(0, true, 17), (3, true, 31), (8, true, 22), (9, true, 22), (11, true, 59), (13, true, 14), (14, true, 8), (15, true, 1), (16, true, 4), (17, true, 4), (19, true, 4), (21, true, 2), (26, true, 7), (28, true, 7), (29, true, 2), (30, true, 4), (31, true, 10), (32, true, 4), (34, true, 101), (37, true, 2), (39, true, 49), (41, true, 2), (42, true, 41), (46, true, 1), (47, true, 6), (50, true, 9), (51, true, 29), (52, true, 15), (53, true, 17), (55, true, 20), (56, true, 18), (58, true, 2), (59, true, 12), (64, true, 8), (66, true, 14), (70, true, 10), (71, true, 2), (72, true, 2), (75, true, 2), (78, true, 4), (79, true, 6), (83, true, 7), (85, true, 2), (87, true, 9), (88, true, 2), (91, true, 2), (92, true, 2), (94, true, 17), (95, true, 31), (96, true, 8), (97, true, 2), (100, true, 7), (101, true, 7), (102, true, 7), (103, true, 7), (104, true, 7), (105, true, 7), (106, true, 7), (107, true, 7), (108, true, 7), (109, true, 7), (110, true, 29), (111, true, 32), (112, true, 10), (114, true, 49), (115, true, 26), (117, false, 2), (118, false, 2), (119, false, 2), (120, false, 105), (122, false, 41)])
    (bcert := [(1188, false, 7), (1189, false, 7), (1190, false, 7), (1192, false, 7), (1196, false, 7), (1197, false, 7), (1198, false, 7), (1204, false, 7), (1220, false, 7), (1224, false, 7), (1252, false, 7), (1253, false, 7), (1254, false, 7), (1256, false, 7), (1260, false, 7), (1261, false, 7), (1262, false, 7), (1268, false, 7), (1284, false, 7), (1288, false, 7), (1316, false, 7), (1317, false, 7), (1318, false, 7), (1320, false, 7), (1324, false, 7), (1325, false, 7), (1326, false, 7), (1332, false, 7), (1348, false, 7), (1352, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse5)
    (cert := [(0, true, 3), (2, true, 5), (3, true, 8), (6, true, 8), (8, true, 8), (10, true, 4), (16, true, 4), (17, true, 4), (19, true, 4), (24, true, 20), (30, true, 4), (31, true, 8), (32, true, 4), (34, true, 15), (41, true, 7), (43, true, 28), (44, true, 4), (45, true, 1), (51, true, 4), (52, true, 8), (53, true, 8), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 7), (59, true, 12), (64, true, 8), (66, true, 12), (70, true, 8), (72, true, 7), (75, true, 1), (76, true, 6), (79, true, 15), (82, true, 3), (88, true, 3), (90, true, 3), (91, true, 1), (94, true, 8), (95, true, 8), (96, true, 8), (110, true, 4), (111, true, 16), (112, true, 8), (117, false, 7), (120, false, 19), (121, false, 20), (122, true, 33)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

