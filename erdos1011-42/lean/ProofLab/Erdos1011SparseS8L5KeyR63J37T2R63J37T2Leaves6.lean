import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse6

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse6)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 10), (3, true, 1), (4, true, 2), (5, true, 3), (7, true, 2), (8, true, 2), (9, true, 2), (14, true, 1), (16, true, 1), (17, true, 1), (22, true, 1), (24, true, 18), (25, true, 1), (26, true, 2), (28, true, 1), (29, true, 1), (36, true, 2), (40, true, 9), (44, true, 2), (45, true, 1), (46, true, 1), (47, true, 10), (49, true, 2), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (56, true, 2), (60, true, 2), (61, true, 4), (63, true, 1), (68, true, 1), (70, true, 1), (73, true, 3), (74, true, 3), (75, true, 1), (97, true, 9), (98, false, 18), (99, false, 3), (100, true, 2), (102, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse6)
    (cert := [(0, true, 2), (4, true, 6), (8, true, 6), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (19, true, 2), (24, true, 10), (26, true, 2), (27, true, 2), (29, true, 2), (30, true, 44), (33, true, 2), (35, true, 2), (37, true, 4), (39, true, 2), (41, true, 6), (42, true, 6), (43, true, 2), (44, true, 8), (45, true, 6), (46, true, 6), (47, true, 6), (50, true, 2), (55, true, 2), (57, true, 4), (60, true, 8), (62, true, 10), (63, true, 2), (65, true, 4), (66, true, 4), (69, true, 6), (71, true, 1), (73, true, 6), (75, true, 2), (77, true, 8), (83, true, 4), (86, true, 4), (87, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (97, true, 16), (98, false, 10), (99, false, 4), (100, true, 2), (101, true, 2), (102, true, 10), (103, false, 2), (104, false, 44)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 4), (1220, false, 4), (1221, false, 4), (1222, false, 4), (1228, false, 4), (1229, false, 4), (1230, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 4), (1292, false, 4), (1293, false, 4), (1294, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse6)
    (cert := [(0, true, 24), (4, true, 48), (6, true, 24), (8, true, 48), (9, true, 24), (10, true, 6), (11, true, 24), (15, true, 10), (18, true, 10), (23, true, 4), (24, true, 286), (26, true, 28), (27, true, 10), (29, true, 34), (31, true, 34), (32, true, 10), (34, true, 6), (36, true, 34), (38, true, 14), (39, true, 16), (41, true, 48), (42, true, 38), (43, true, 6), (44, true, 54), (45, true, 48), (46, true, 38), (47, true, 38), (48, true, 10), (50, true, 24), (54, true, 6), (56, true, 54), (58, true, 12), (59, true, 18), (61, true, 78), (64, true, 30), (67, true, 6), (71, true, 3), (72, true, 9), (73, true, 24), (74, true, 42), (75, true, 24), (76, true, 4), (77, true, 30), (81, true, 10), (82, true, 10), (83, true, 20), (84, true, 10), (85, true, 20), (87, true, 20), (88, true, 20), (92, true, 10), (93, true, 20), (95, true, 10), (96, true, 10), (97, true, 100), (98, false, 286), (99, false, 34), (100, true, 28), (101, true, 34), (102, true, 62), (103, false, 6), (104, true, 34)])
    (bcert := [(1188, false, 20), (1189, false, 20), (1190, false, 20), (1192, false, 20), (1196, false, 20), (1197, false, 20), (1198, false, 20), (1204, false, 20), (1206, false, 20), (1208, false, 20), (1220, false, 20), (1222, false, 20), (1224, false, 20), (1228, false, 20), (1230, false, 20), (1236, false, 20), (1238, false, 20), (1240, false, 20), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1272, false, 10), (1284, false, 10), (1286, false, 10), (1288, false, 10), (1292, false, 10), (1294, false, 10), (1300, false, 10), (1302, false, 10), (1304, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse6)
    (cert := [(0, true, 6), (4, true, 12), (6, true, 6), (8, true, 12), (9, true, 6), (11, true, 6), (15, true, 2), (18, true, 2), (20, true, 6), (21, true, 6), (23, true, 2), (24, true, 72), (26, true, 6), (27, true, 6), (29, true, 6), (32, true, 6), (36, true, 12), (38, true, 6), (41, true, 12), (42, true, 12), (44, true, 12), (45, true, 12), (46, true, 12), (47, true, 12), (50, true, 6), (56, true, 12), (60, true, 6), (61, true, 18), (64, true, 6), (72, true, 3), (73, true, 6), (74, true, 12), (75, true, 6), (76, true, 2), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (83, true, 4), (85, true, 4), (87, true, 4), (88, true, 4), (93, true, 4), (95, true, 4), (97, true, 30), (98, false, 72), (99, false, 8), (100, true, 6), (101, true, 6), (102, true, 18), (103, true, 12)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 4), (1220, false, 4), (1222, false, 4), (1224, false, 4), (1228, false, 4), (1230, false, 4), (1236, false, 4), (1238, false, 4), (1240, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

