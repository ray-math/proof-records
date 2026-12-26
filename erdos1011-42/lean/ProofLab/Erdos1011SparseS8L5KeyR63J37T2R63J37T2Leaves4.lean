import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse4)
    (cert := [(0, true, 28), (2, true, 122), (4, true, 12), (5, true, 12), (8, true, 12), (10, true, 12), (12, true, 4), (14, true, 6), (15, true, 6), (16, true, 3), (17, true, 6), (18, true, 12), (19, true, 12), (21, true, 3), (22, true, 24), (23, true, 22), (24, true, 24), (25, true, 12), (26, true, 104), (27, true, 6), (28, true, 12), (29, true, 94), (32, true, 28), (38, true, 12), (41, true, 6), (42, true, 2), (43, true, 10), (49, true, 16), (51, true, 12), (54, true, 18), (55, true, 12), (60, true, 4), (67, true, 12), (70, true, 4), (74, true, 16), (78, true, 4), (80, true, 4), (87, true, 6), (88, true, 16), (89, true, 16), (90, true, 12), (91, true, 3), (92, true, 17), (95, true, 9), (96, true, 9), (97, true, 13), (98, true, 4), (99, true, 4), (100, true, 13), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 13), (105, true, 4), (106, true, 9), (109, false, 18), (110, true, 24), (111, true, 22), (112, false, 94), (113, true, 12), (114, true, 98), (115, true, 70)])
    (bcert := [(1188, false, 13), (1189, false, 13), (1190, false, 13), (1192, false, 13), (1193, false, 13), (1196, false, 13), (1198, false, 13), (1204, false, 13), (1206, false, 13), (1208, false, 13), (1220, false, 13), (1221, false, 13), (1222, false, 9), (1224, false, 13), (1225, false, 13), (1228, false, 9), (1230, false, 9), (1236, false, 13), (1238, false, 9), (1240, false, 13), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1288, false, 4), (1289, false, 4), (1300, false, 4), (1304, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse4)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (9, true, 4), (14, true, 2), (15, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (26, true, 2), (27, true, 2), (32, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 60), (43, true, 9), (45, true, 6), (52, true, 6), (54, true, 9), (55, true, 2), (56, true, 4), (59, true, 6), (64, true, 6), (68, true, 12), (72, true, 2), (76, true, 1), (84, true, 3), (85, true, 3), (89, true, 2), (90, true, 2), (109, false, 9), (113, false, 60)])
    (bcert := [(166, false, 1), (172, false, 1), (180, false, 1), (230, false, 1), (236, false, 1), (244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse4)
    (cert := [(0, true, 4), (2, true, 4), (4, true, 2), (6, true, 2), (12, true, 2), (14, true, 1), (15, true, 1), (17, true, 1), (18, true, 2), (19, true, 2), (20, true, 2), (26, true, 1), (27, true, 1), (31, true, 2), (32, true, 4), (33, true, 18), (37, true, 2), (40, true, 4), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (46, true, 1), (47, true, 2), (50, true, 2), (53, true, 3), (55, true, 2), (58, true, 2), (61, true, 2), (63, true, 2), (66, true, 1), (67, true, 3), (71, true, 2), (75, true, 3), (79, true, 2), (82, true, 2), (83, true, 1), (85, true, 1), (88, true, 4), (89, true, 4), (90, true, 2), (92, true, 4), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (109, false, 4), (110, true, 4), (111, true, 3), (112, true, 2), (113, true, 4), (114, false, 18)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1220, false, 2), (1221, false, 2), (1224, false, 2), (1225, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1304, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse4)
    (cert := [(0, true, 80), (2, true, 80), (3, true, 10), (4, true, 40), (6, true, 30), (7, true, 10), (10, true, 30), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 15), (15, true, 15), (16, true, 20), (17, true, 15), (18, true, 50), (19, true, 40), (20, true, 80), (21, true, 20), (26, true, 15), (27, true, 15), (30, true, 5), (31, true, 190), (32, true, 80), (34, true, 60), (35, true, 6), (40, true, 235), (41, true, 15), (42, true, 30), (44, true, 6), (46, true, 165), (48, true, 40), (50, true, 30), (53, true, 45), (55, true, 30), (57, true, 6), (62, true, 6), (65, true, 12), (66, true, 24), (69, true, 10), (73, true, 40), (77, true, 10), (81, true, 10), (86, true, 6), (87, true, 9), (88, true, 60), (89, true, 50), (90, true, 30), (92, true, 60), (93, true, 20), (94, true, 20), (97, true, 40), (99, true, 10), (100, true, 40), (101, true, 10), (102, true, 10), (103, true, 40), (104, true, 10), (105, true, 10), (106, true, 30), (107, true, 10), (108, true, 10), (109, false, 210), (110, true, 164), (111, true, 65), (112, true, 195), (113, true, 235), (114, true, 60)])
    (bcert := [(1188, false, 20), (1189, false, 20), (1190, false, 20), (1192, false, 20), (1193, false, 20), (1196, false, 20), (1198, false, 10), (1204, false, 20), (1206, false, 10), (1208, false, 20), (1220, false, 20), (1221, false, 20), (1222, false, 10), (1224, false, 20), (1225, false, 20), (1228, false, 10), (1236, false, 20), (1240, false, 20), (1252, false, 50), (1253, false, 50), (1254, false, 50), (1256, false, 50), (1257, false, 40), (1260, false, 50), (1262, false, 50), (1268, false, 50), (1270, false, 50), (1272, false, 50), (1284, false, 50), (1285, false, 50), (1286, false, 40), (1288, false, 40), (1289, false, 40), (1292, false, 30), (1294, false, 30), (1300, false, 40), (1302, false, 30), (1304, false, 40), (1316, false, 10), (1317, false, 10), (1318, false, 10), (1348, false, 10), (1349, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

