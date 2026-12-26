import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse3)
    (cert := [(0, true, 20), (1, true, 6), (5, true, 14), (10, true, 10), (12, true, 10), (14, true, 30), (17, true, 10), (19, true, 10), (20, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 20), (28, true, 20), (29, true, 20), (35, true, 10), (36, true, 10), (39, true, 10), (40, true, 174), (44, true, 10), (45, true, 10), (47, true, 4), (49, true, 10), (50, true, 10), (51, true, 10), (54, true, 20), (56, true, 4), (57, true, 20), (60, true, 10), (62, true, 10), (64, true, 30), (68, true, 30), (69, true, 10), (70, true, 4), (72, true, 4), (74, true, 6), (75, true, 2), (76, true, 6), (78, true, 4), (82, true, 10), (84, true, 10), (85, true, 14), (87, true, 2), (88, true, 3), (92, true, 20), (93, true, 20), (94, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (104, true, 10), (105, true, 10), (106, true, 10), (111, true, 10), (112, true, 10), (113, true, 10), (115, true, 10), (116, true, 10), (119, false, 40), (120, true, 56), (121, false, 184)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1190, false, 10), (1192, false, 10), (1193, false, 10), (1196, false, 10), (1197, false, 10), (1198, false, 10), (1204, false, 10), (1208, false, 10), (1220, false, 10), (1221, false, 10), (1222, false, 10), (1224, false, 10), (1225, false, 10), (1228, false, 10), (1229, false, 10), (1230, false, 10), (1236, false, 10), (1240, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse3)
    (cert := [(0, true, 4), (2, true, 4), (3, true, 6), (4, true, 4), (5, true, 12), (10, true, 4), (11, true, 4), (12, true, 4), (19, true, 2), (20, true, 2), (25, true, 2), (27, true, 4), (28, true, 4), (29, true, 4), (32, true, 23), (35, true, 2), (36, true, 2), (38, true, 8), (41, true, 4), (46, true, 3), (52, true, 2), (53, true, 4), (55, true, 3), (60, true, 2), (61, true, 2), (63, true, 2), (65, true, 4), (66, true, 4), (70, true, 3), (73, true, 3), (74, true, 7), (79, true, 1), (86, true, 1), (89, true, 1), (90, true, 1), (93, true, 4), (94, true, 4), (119, false, 6), (120, true, 9), (121, true, 2), (122, false, 8), (123, false, 23)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse3)
    (cert := [(0, true, 16), (5, true, 6), (6, true, 10), (7, true, 14), (8, true, 2), (9, true, 2), (10, true, 14), (12, true, 14), (15, true, 2), (19, true, 13), (20, true, 13), (21, true, 2), (22, true, 10), (23, true, 1), (24, true, 1), (25, true, 13), (26, true, 12), (27, true, 14), (28, true, 14), (29, true, 16), (30, true, 2), (33, true, 14), (34, true, 92), (36, true, 13), (37, true, 2), (41, true, 13), (43, true, 12), (48, true, 2), (53, true, 27), (58, true, 2), (59, true, 25), (61, true, 1), (63, true, 3), (64, true, 3), (65, true, 16), (67, true, 26), (76, true, 14), (78, true, 2), (88, true, 6), (91, true, 1), (92, true, 14), (93, true, 4), (94, true, 14), (95, true, 2), (119, false, 27), (120, true, 44), (122, false, 12), (123, true, 14), (124, false, 105)])
    (bcert := [(308, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse3)
    (cert := [(0, true, 20), (5, true, 68), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 2), (16, true, 6), (18, true, 4), (19, true, 6), (20, true, 6), (24, true, 2), (25, true, 6), (26, true, 2), (27, true, 16), (28, true, 16), (29, true, 24), (31, true, 8), (33, true, 10), (35, true, 70), (36, true, 6), (38, true, 54), (41, true, 20), (42, true, 2), (52, true, 4), (54, true, 12), (58, true, 10), (61, true, 18), (63, true, 14), (65, true, 2), (66, true, 12), (71, true, 4), (76, true, 10), (77, true, 10), (80, true, 10), (81, true, 10), (83, true, 4), (88, true, 1), (91, true, 4), (92, true, 20), (93, true, 20), (94, true, 10), (96, true, 20), (101, true, 6), (102, true, 10), (103, true, 6), (107, true, 4), (108, true, 10), (109, true, 10), (110, true, 10), (112, true, 4), (114, true, 10), (115, true, 10), (117, true, 4), (118, true, 6), (119, false, 22), (120, true, 56), (121, true, 14), (122, false, 56), (123, true, 10), (124, true, 64), (125, false, 8)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1190, false, 10), (1192, false, 10), (1193, false, 10), (1196, false, 10), (1197, false, 6), (1198, false, 4), (1204, false, 10), (1206, false, 10), (1208, false, 10), (1220, false, 10), (1221, false, 10), (1222, false, 6), (1224, false, 10), (1225, false, 10), (1228, false, 6), (1229, false, 6), (1236, false, 10), (1238, false, 6), (1240, false, 10), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 6), (1288, false, 10), (1289, false, 10), (1300, false, 10), (1302, false, 6), (1304, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

