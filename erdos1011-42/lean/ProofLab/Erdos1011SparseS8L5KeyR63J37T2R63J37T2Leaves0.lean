import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse0)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 3), (5, true, 6), (6, true, 8), (10, true, 6), (11, true, 3), (12, true, 6), (13, true, 6), (14, true, 1), (16, true, 1), (19, true, 2), (20, true, 3), (21, true, 1), (22, true, 3), (26, true, 3), (28, true, 1), (29, true, 1), (32, true, 46), (35, true, 3), (36, true, 1), (37, true, 17), (41, true, 3), (43, true, 1), (44, true, 1), (45, true, 7), (50, true, 1), (51, true, 1), (53, true, 8), (54, true, 1), (55, true, 7), (60, true, 2), (64, true, 6), (66, true, 5), (67, true, 4), (69, true, 6), (74, true, 1), (76, true, 7), (78, true, 2), (79, true, 2), (82, true, 5), (85, true, 13), (89, true, 2), (91, true, 6), (94, true, 2), (95, true, 2), (97, true, 4), (101, true, 1), (102, true, 2), (104, true, 7), (105, true, 8), (106, true, 6), (107, true, 4), (113, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (124, true, 2), (127, false, 9), (128, false, 7), (129, false, 46), (130, false, 20)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1220, false, 2), (1221, false, 2), (1224, false, 2), (1225, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1304, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse0)
    (cert := [(0, true, 11), (2, true, 2), (4, true, 8), (6, true, 9), (10, true, 8), (11, true, 8), (13, true, 8), (15, true, 8), (18, true, 2), (19, true, 1), (20, true, 8), (22, true, 8), (26, true, 8), (32, true, 88), (35, true, 8), (38, true, 43), (41, true, 8), (45, true, 16), (51, true, 2), (53, true, 22), (55, true, 16), (58, true, 35), (61, true, 3), (63, true, 16), (68, true, 24), (69, true, 10), (71, true, 3), (72, true, 3), (76, true, 16), (78, true, 1), (80, true, 8), (82, true, 8), (85, true, 32), (88, true, 3), (91, true, 11), (93, true, 3), (95, true, 1), (97, true, 8), (102, true, 8), (104, true, 11), (105, true, 11), (106, true, 8), (107, true, 6), (113, true, 3), (115, true, 1), (116, true, 3), (117, true, 3), (118, true, 3), (119, true, 1), (120, true, 3), (121, true, 3), (124, true, 1), (125, true, 2), (127, false, 59), (128, false, 16), (129, false, 88), (130, true, 35)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1193, false, 3), (1196, false, 3), (1198, false, 3), (1204, false, 3), (1206, false, 3), (1208, false, 3), (1220, false, 3), (1221, false, 3), (1222, false, 2), (1224, false, 3), (1225, false, 3), (1236, false, 3), (1238, false, 2), (1240, false, 3), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 3), (1284, false, 3), (1285, false, 3), (1286, false, 2), (1288, false, 3), (1289, false, 3), (1300, false, 3), (1302, false, 2), (1304, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse0)
    (cert := [(0, true, 252), (3, true, 138), (6, true, 100), (7, true, 382), (8, true, 8), (9, true, 238), (10, true, 366), (13, true, 358), (17, true, 8), (19, true, 32), (20, true, 354), (22, true, 354), (23, true, 298), (24, true, 20), (25, true, 32), (26, true, 354), (27, true, 350), (30, true, 8), (31, true, 8), (33, true, 374), (34, true, 2748), (38, true, 354), (39, true, 8), (41, true, 354), (42, true, 350), (46, true, 144), (47, true, 8), (48, true, 16), (52, true, 712), (56, true, 144), (58, true, 12), (59, true, 24), (62, true, 708), (66, true, 28), (67, true, 28), (68, true, 386), (70, true, 716), (75, true, 144), (78, true, 16), (79, true, 74), (81, true, 70), (84, true, 214), (86, true, 288), (89, true, 16), (90, true, 164), (93, true, 16), (95, true, 24), (96, true, 140), (99, true, 140), (100, true, 35), (103, true, 4), (104, true, 390), (105, true, 398), (106, true, 358), (107, true, 32), (108, true, 8), (109, true, 8), (110, true, 8), (111, true, 8), (112, true, 16), (113, true, 24), (114, true, 8), (115, true, 16), (116, true, 16), (117, true, 24), (118, true, 16), (119, true, 24), (120, true, 8), (121, true, 16), (122, true, 8), (123, true, 8), (124, true, 16), (126, true, 8), (127, false, 724), (128, false, 144), (129, true, 374), (130, false, 350), (131, false, 3102)])
    (bcert := [(308, false, 270), (1188, false, 24), (1189, false, 24), (1190, false, 24), (1192, false, 24), (1193, false, 16), (1196, false, 24), (1198, false, 24), (1204, false, 24), (1206, false, 24), (1208, false, 16), (1220, false, 24), (1221, false, 16), (1224, false, 24), (1225, false, 16), (1236, false, 16), (1240, false, 16), (1252, false, 16), (1253, false, 16), (1254, false, 16), (1256, false, 16), (1257, false, 16), (1260, false, 16), (1262, false, 16), (1268, false, 16), (1272, false, 16), (1284, false, 16), (1285, false, 16), (1288, false, 16), (1289, false, 16), (1300, false, 16), (1304, false, 16), (1316, false, 8), (1320, false, 8), (1348, false, 8), (1352, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse0)
    (cert := [(6, true, 1), (15, true, 2), (35, true, 1), (38, true, 1), (40, true, 1), (49, true, 22), (53, true, 3), (57, true, 2), (65, true, 2), (68, true, 3), (73, true, 2), (77, true, 2), (83, true, 2), (87, true, 4), (92, true, 1), (98, true, 1), (102, true, 1), (127, false, 3), (128, false, 2), (130, false, 1), (132, false, 22)])
    (bcert := [(166, false, 1), (172, false, 1), (180, false, 1), (244, false, 1), (265, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

