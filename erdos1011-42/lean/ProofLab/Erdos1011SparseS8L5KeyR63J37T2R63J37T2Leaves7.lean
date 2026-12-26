import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse7

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse7)
    (cert := [(0, true, 7), (2, true, 7), (4, true, 25), (5, true, 30), (9, true, 30), (10, true, 30), (12, true, 3), (13, true, 7), (14, true, 16), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 7), (22, true, 7), (23, true, 46), (24, true, 39), (27, true, 257), (30, true, 5), (31, true, 23), (32, true, 5), (33, true, 5), (35, true, 23), (36, true, 33), (38, true, 23), (39, true, 15), (42, true, 33), (44, true, 64), (45, true, 25), (46, true, 30), (48, true, 10), (53, true, 7), (55, true, 1), (56, true, 2), (57, true, 33), (59, true, 7), (60, true, 3), (61, true, 43), (64, true, 28), (69, true, 1), (70, true, 4), (71, true, 5), (74, true, 30), (75, true, 7), (76, true, 23), (77, true, 23), (78, true, 23), (79, true, 23), (80, true, 23), (81, true, 23), (83, true, 23), (84, true, 23), (85, true, 23), (90, true, 23), (96, true, 23), (98, true, 104), (99, false, 257), (100, true, 50), (101, false, 15), (102, false, 39)])
    (bcert := [(1188, false, 23), (1189, false, 23), (1190, false, 23), (1192, false, 23), (1196, false, 23), (1197, false, 23), (1198, false, 23), (1204, false, 23), (1206, false, 23), (1208, false, 23), (1220, false, 23), (1222, false, 23), (1224, false, 23), (1228, false, 23), (1230, false, 23), (1236, false, 23), (1238, false, 23), (1240, false, 23)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse7)
    (cert := [(0, true, 44), (4, true, 73), (5, true, 86), (7, true, 40), (9, true, 82), (11, true, 31), (13, true, 40), (17, true, 6), (18, true, 11), (19, true, 11), (20, true, 11), (21, true, 42), (22, true, 42), (25, true, 40), (26, true, 42), (27, true, 544), (30, true, 11), (31, true, 36), (32, true, 11), (33, true, 11), (35, true, 34), (36, true, 76), (38, true, 36), (39, true, 51), (42, true, 80), (44, true, 73), (45, true, 73), (46, true, 84), (48, true, 22), (55, true, 22), (57, true, 78), (59, true, 40), (61, true, 120), (64, true, 51), (65, true, 2), (66, true, 4), (68, true, 1), (69, true, 3), (70, true, 9), (71, true, 11), (72, true, 9), (73, true, 46), (74, true, 84), (75, true, 40), (76, true, 46), (77, true, 36), (78, true, 34), (79, true, 36), (80, true, 36), (81, true, 40), (83, true, 38), (84, true, 40), (85, true, 40), (86, true, 2), (87, true, 4), (88, true, 2), (89, true, 4), (90, true, 40), (92, true, 2), (93, true, 2), (95, true, 2), (96, true, 40), (98, true, 179), (99, false, 544), (100, true, 44), (101, false, 51), (102, true, 82)])
    (bcert := [(1188, false, 42), (1189, false, 42), (1190, false, 42), (1192, false, 42), (1196, false, 42), (1197, false, 42), (1198, false, 42), (1204, false, 42), (1206, false, 40), (1208, false, 40), (1220, false, 42), (1221, false, 2), (1222, false, 42), (1224, false, 40), (1228, false, 42), (1229, false, 2), (1230, false, 42), (1236, false, 38), (1238, false, 36), (1240, false, 38), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 4), (1262, false, 6), (1268, false, 6), (1270, false, 6), (1272, false, 4), (1284, false, 6), (1286, false, 4), (1288, false, 4), (1292, false, 4), (1294, false, 4), (1300, false, 2), (1304, false, 2), (1316, false, 2), (1317, false, 2), (1320, false, 2), (1332, false, 2), (1348, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse7)
    (cert := [(0, true, 18), (4, true, 18), (5, true, 24), (7, true, 2), (9, true, 12), (10, true, 6), (13, true, 6), (15, true, 4), (16, true, 4), (17, true, 4), (21, true, 12), (22, true, 18), (23, true, 18), (27, true, 54), (36, true, 6), (39, true, 6), (42, true, 6), (44, true, 6), (45, true, 18), (47, true, 6), (50, true, 18), (51, true, 12), (52, true, 12), (57, true, 6), (59, true, 6), (61, true, 12), (64, true, 6), (67, true, 6), (72, true, 3), (73, true, 18), (74, true, 24), (75, true, 6), (76, true, 18), (82, true, 6), (85, true, 6), (87, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (94, true, 6), (97, true, 6), (98, true, 18), (99, false, 54), (100, true, 42), (101, true, 36)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1190, false, 12), (1192, false, 12), (1193, false, 12), (1196, false, 12), (1198, false, 12), (1204, false, 12), (1206, false, 6), (1208, false, 12), (1220, false, 12), (1221, false, 12), (1222, false, 6), (1224, false, 12), (1225, false, 12), (1228, false, 6), (1230, false, 6), (1236, false, 12), (1240, false, 12), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 6), (1260, false, 12), (1261, false, 6), (1262, false, 12), (1268, false, 12), (1270, false, 12), (1272, false, 6), (1284, false, 12), (1285, false, 6), (1286, false, 6), (1288, false, 12), (1289, false, 6), (1292, false, 6), (1294, false, 6), (1300, false, 6), (1304, false, 6), (1316, false, 6), (1318, false, 6), (1320, false, 6), (1324, false, 6), (1326, false, 6), (1348, false, 6), (1352, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse7)
    (cert := [(0, true, 3), (1, true, 1), (3, true, 1), (5, true, 2), (6, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (12, true, 1), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 1), (23, true, 3), (28, true, 3), (29, true, 14), (32, true, 2), (33, true, 2), (34, true, 22), (37, true, 4), (40, true, 6), (41, true, 2), (43, true, 2), (44, true, 1), (45, true, 1), (46, true, 3), (49, true, 4), (50, true, 1), (51, true, 1), (53, true, 3), (54, true, 1), (58, true, 4), (60, true, 4), (62, true, 8), (63, true, 2), (70, true, 2), (71, true, 2), (73, true, 3), (74, true, 3), (75, true, 3), (99, true, 3), (100, false, 16), (101, false, 22)])
    (bcert := [(300, false, 1), (308, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

