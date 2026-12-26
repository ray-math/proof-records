import ProofLab.Erdos1011SparseS8L5KeyR127J37T2R127J37T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse2)
    (cert := [(2, true, 10), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 38), (20, true, 2), (21, true, 26), (22, true, 12), (27, true, 12), (39, true, 26), (40, true, 16), (44, true, 16), (47, true, 6), (48, true, 90), (49, true, 6), (51, true, 90), (56, true, 26), (60, true, 64), (65, true, 16), (67, true, 6), (71, true, 2), (72, true, 4), (74, true, 4), (75, true, 2), (78, true, 6), (79, true, 6), (87, true, 16), (97, true, 3), (99, true, 10), (100, true, 26), (101, true, 26), (102, true, 26), (133, true, 28), (134, false, 12), (135, true, 26), (136, false, 12), (137, false, 64), (138, true, 90), (139, true, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse2)
    (cert := [(10, true, 2), (41, true, 7), (43, true, 1), (54, true, 1), (56, true, 3), (88, true, 2), (98, true, 1), (138, false, 7)])
    (bcert := [(137, false, 1), (230, false, 1), (236, false, 1), (244, false, 1), (261, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse2)
    (cert := [(0, true, 266), (4, true, 434), (7, true, 278), (12, true, 86), (13, true, 90), (15, true, 38), (16, true, 110), (17, true, 122), (18, true, 34), (20, true, 422), (21, true, 422), (25, true, 76), (26, true, 80), (27, true, 1020), (28, true, 164), (29, true, 12), (30, true, 8), (31, true, 164), (32, true, 12), (34, true, 176), (35, true, 12), (36, true, 148), (37, true, 160), (38, true, 156), (39, true, 156), (40, true, 70), (42, true, 434), (44, true, 70), (45, true, 12), (46, true, 20), (47, true, 10), (48, true, 70), (49, true, 30), (55, true, 110), (58, true, 20), (61, true, 286), (62, true, 208), (63, true, 426), (65, true, 70), (67, true, 20), (68, true, 10), (72, true, 30), (73, true, 12), (75, true, 30), (76, true, 30), (79, true, 42), (84, true, 8), (89, true, 78), (92, true, 20), (95, true, 12), (97, true, 15), (99, true, 40), (100, true, 258), (101, true, 426), (102, true, 110), (103, true, 156), (104, true, 12), (106, true, 20), (112, true, 12), (113, true, 12), (116, true, 8), (119, true, 8), (121, true, 20), (124, true, 12), (126, true, 148), (128, true, 8), (131, true, 12), (132, true, 156), (133, true, 844), (134, false, 1020), (135, true, 156), (136, false, 12), (137, true, 920), (138, true, 434)])
    (bcert := [(1252, false, 156), (1253, false, 156), (1254, false, 156), (1256, false, 156), (1257, false, 156), (1260, false, 156), (1262, false, 156), (1268, false, 156), (1272, false, 156), (1284, false, 156), (1285, false, 156), (1286, false, 148), (1288, false, 156), (1289, false, 156), (1292, false, 148), (1294, false, 148), (1300, false, 156), (1304, false, 156), (1316, false, 156), (1318, false, 144), (1320, false, 156), (1324, false, 144), (1326, false, 144), (1348, false, 148), (1350, false, 136), (1352, false, 148), (1356, false, 136), (1358, false, 136)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J37t2_sparse2)
    (cert := [(0, true, 180), (1, true, 60), (4, true, 120), (7, true, 160), (8, true, 140), (10, true, 124), (11, true, 9), (14, true, 20), (16, true, 40), (17, true, 20), (19, true, 20), (20, true, 200), (21, true, 180), (23, true, 160), (24, true, 160), (25, true, 20), (27, true, 405), (30, true, 20), (31, true, 20), (32, true, 20), (33, true, 20), (35, true, 20), (36, true, 40), (37, true, 40), (38, true, 40), (39, true, 160), (40, true, 136), (43, true, 9), (44, true, 136), (47, true, 8), (48, true, 136), (50, true, 8), (52, true, 9), (53, true, 20), (54, true, 9), (56, true, 122), (57, true, 151), (59, true, 20), (64, true, 40), (65, true, 136), (66, true, 20), (67, true, 4), (68, true, 4), (69, true, 40), (70, true, 40), (71, true, 8), (73, true, 20), (75, true, 8), (77, true, 8), (80, true, 8), (81, true, 40), (82, true, 20), (83, true, 20), (85, true, 20), (86, true, 40), (87, true, 80), (89, true, 105), (90, true, 20), (91, true, 20), (93, true, 20), (94, true, 40), (95, true, 40), (96, true, 40), (97, true, 4), (98, true, 9), (99, true, 119), (100, true, 191), (101, true, 180), (102, true, 140), (103, true, 20), (105, true, 20), (107, true, 20), (108, true, 40), (109, true, 20), (110, true, 40), (111, true, 40), (112, true, 20), (114, true, 40), (115, true, 20), (116, true, 20), (117, true, 20), (118, true, 40), (119, true, 40), (120, true, 20), (121, true, 20), (122, true, 20), (123, true, 40), (124, true, 40), (125, true, 40), (127, true, 20), (129, true, 20), (130, true, 20), (133, true, 380), (134, false, 405), (135, true, 160), (136, true, 320)])
    (bcert := [(1252, false, 20), (1253, false, 20), (1254, false, 20), (1256, false, 20), (1257, false, 20), (1260, false, 20), (1262, false, 20), (1268, false, 20), (1284, false, 20), (1285, false, 20), (1288, false, 20), (1289, false, 20), (1316, false, 20), (1318, false, 20), (1324, false, 20), (1326, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

