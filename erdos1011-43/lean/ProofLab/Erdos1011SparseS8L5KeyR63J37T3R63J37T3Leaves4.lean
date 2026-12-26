import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse4)
    (cert := [(0, true, 26), (2, true, 22), (3, true, 14), (4, true, 26), (5, true, 2), (7, true, 4), (9, true, 20), (10, true, 8), (12, true, 18), (16, true, 4), (22, true, 4), (29, true, 4), (31, true, 22), (35, true, 4), (37, true, 4), (38, true, 4), (40, true, 4), (43, true, 162), (47, true, 22), (50, true, 4), (57, true, 4), (60, true, 22), (61, true, 4), (62, true, 4), (63, true, 4), (65, true, 4), (68, true, 166), (69, true, 140), (73, true, 22), (76, true, 22), (80, true, 22), (83, true, 4), (87, true, 26), (88, true, 26), (95, true, 22), (98, true, 2), (99, true, 2), (100, true, 14), (102, true, 8), (103, true, 44), (108, true, 4), (110, true, 4), (111, true, 4), (113, true, 4), (121, true, 11), (122, true, 26), (123, true, 26), (124, true, 22), (126, true, 4), (152, true, 166), (153, false, 140), (154, true, 162), (156, true, 30), (157, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse4)
    (cert := [(0, true, 160), (7, true, 6), (9, true, 250), (12, true, 152), (13, true, 122), (15, true, 6), (17, true, 100), (18, true, 36), (20, true, 137), (24, true, 137), (25, true, 92), (26, true, 5), (32, true, 152), (33, true, 122), (36, true, 3), (39, true, 5), (40, true, 54), (41, true, 46), (42, true, 5), (45, true, 137), (46, true, 2189), (48, true, 92), (49, true, 137), (52, true, 1205), (55, true, 5), (58, true, 89), (59, true, 366), (62, true, 3), (64, true, 97), (66, true, 100), (67, true, 97), (70, true, 247), (71, true, 155), (72, true, 127), (73, true, 118), (74, true, 166), (75, true, 89), (78, true, 366), (79, true, 10), (80, true, 118), (84, true, 258), (86, true, 16), (88, true, 500), (92, true, 366), (93, true, 97), (96, true, 122), (97, true, 152), (101, true, 363), (105, true, 640), (109, true, 140), (112, true, 97), (114, true, 100), (115, true, 234), (117, true, 137), (122, true, 252), (123, true, 166), (124, true, 152), (125, true, 5), (128, true, 89), (130, true, 3), (131, true, 3), (132, true, 3), (133, true, 6), (134, true, 3), (135, true, 3), (136, true, 3), (137, true, 3), (138, true, 6), (139, true, 3), (140, true, 3), (141, true, 3), (142, true, 3), (143, true, 3), (144, true, 3), (145, true, 3), (146, true, 6), (147, true, 3), (148, true, 3), (149, true, 3), (150, true, 3), (151, true, 3), (153, true, 402), (154, false, 2189), (155, false, 1342)])
    (bcert := [(166, false, 101), (300, false, 283), (1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1196, false, 3), (1197, false, 3), (1198, false, 3), (1204, false, 3), (1220, false, 3), (1224, false, 3), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1261, false, 3), (1262, false, 3), (1268, false, 3), (1284, false, 3), (1316, false, 3), (1317, false, 3), (1318, false, 3), (1324, false, 3), (1325, false, 3), (1326, false, 3), (1348, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse4)
    (cert := [(0, true, 70), (1, true, 32), (4, true, 45), (6, true, 70), (7, true, 28), (9, true, 77), (11, true, 70), (12, true, 49), (14, true, 10), (15, true, 7), (19, true, 10), (25, true, 7), (27, true, 10), (28, true, 7), (30, true, 10), (32, true, 60), (33, true, 20), (34, true, 7), (36, true, 7), (38, true, 7), (40, true, 7), (46, true, 500), (48, true, 10), (53, true, 70), (54, true, 7), (56, true, 10), (57, true, 7), (58, true, 10), (59, true, 80), (61, true, 7), (62, true, 7), (63, true, 7), (65, true, 7), (68, true, 77), (70, true, 77), (71, true, 77), (72, true, 70), (75, true, 10), (78, true, 80), (79, true, 70), (87, true, 70), (90, true, 7), (94, true, 10), (96, true, 30), (97, true, 50), (98, true, 7), (101, true, 80), (105, true, 150), (107, true, 7), (109, true, 17), (111, true, 7), (113, true, 7), (115, true, 10), (120, true, 5), (121, true, 30), (122, true, 60), (123, true, 77), (124, true, 70), (129, true, 7), (152, true, 77), (153, true, 144), (154, false, 500), (155, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse4)
    (cert := [(0, true, 20), (1, true, 4), (4, true, 16), (7, true, 2), (8, true, 16), (9, true, 18), (12, true, 18), (15, true, 2), (18, true, 12), (20, true, 12), (21, true, 2), (23, true, 6), (24, true, 12), (25, true, 6), (32, true, 4), (36, true, 2), (44, true, 78), (47, true, 18), (49, true, 12), (50, true, 2), (51, true, 6), (53, true, 12), (54, true, 6), (60, true, 4), (62, true, 2), (70, true, 18), (71, true, 18), (73, true, 30), (77, true, 4), (79, true, 6), (80, true, 6), (81, true, 18), (82, true, 2), (85, true, 24), (87, true, 8), (88, true, 8), (89, true, 2), (90, true, 4), (91, true, 20), (96, true, 4), (100, true, 4), (104, true, 6), (106, true, 16), (109, true, 2), (116, true, 3), (118, true, 4), (119, true, 2), (122, true, 18), (123, true, 18), (124, true, 18), (127, true, 2), (153, true, 36), (154, true, 18), (155, false, 90)])
    (bcert := [(308, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

