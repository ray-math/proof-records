import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse2)
    (cert := [(0, true, 26), (1, true, 22), (3, true, 26), (5, true, 6), (6, true, 14), (7, true, 22), (8, true, 14), (9, true, 2), (11, true, 8), (13, true, 4), (14, true, 4), (15, true, 4), (17, true, 4), (18, true, 14), (19, true, 14), (20, true, 14), (33, true, 88), (34, true, 4), (35, true, 126), (37, true, 4), (38, true, 4), (39, true, 12), (40, true, 8), (41, true, 8), (42, true, 22), (45, true, 8), (46, true, 4), (47, true, 4), (49, true, 12), (50, true, 26), (51, true, 18), (54, true, 14), (56, true, 18), (59, true, 4), (60, true, 4), (61, true, 10), (62, true, 8), (63, true, 8), (65, true, 12), (66, true, 22), (68, true, 22), (70, true, 36), (71, true, 6), (72, true, 6), (73, true, 4), (76, true, 4), (77, true, 16), (78, true, 4), (79, true, 3), (80, true, 18), (81, true, 18), (82, true, 14), (84, true, 12), (87, true, 12), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 4), (93, true, 4), (94, true, 12), (98, true, 12), (99, true, 8), (100, true, 8), (101, true, 8), (102, true, 8), (103, true, 4), (104, true, 4), (105, true, 12), (106, true, 12), (108, true, 4), (109, true, 8), (111, true, 26), (113, false, 88), (114, true, 28), (115, false, 126), (116, false, 12)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1190, false, 12), (1192, false, 12), (1196, false, 12), (1197, false, 12), (1198, false, 12), (1204, false, 12), (1206, false, 12), (1220, false, 12), (1221, false, 4), (1222, false, 12), (1224, false, 4), (1225, false, 4), (1228, false, 12), (1229, false, 4), (1230, false, 12), (1236, false, 8), (1238, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse2)
    (cert := [(0, true, 22), (3, true, 25), (6, true, 19), (7, true, 9), (8, true, 90), (10, true, 16), (11, true, 3), (13, true, 6), (14, true, 16), (15, true, 16), (17, true, 16), (18, true, 6), (19, true, 164), (20, true, 19), (21, true, 13), (22, true, 74), (28, true, 71), (32, true, 3), (33, true, 34), (34, true, 16), (35, true, 202), (36, true, 3), (37, true, 16), (38, true, 16), (39, true, 6), (40, true, 3), (43, true, 35), (45, true, 3), (46, true, 6), (47, true, 6), (49, true, 6), (51, true, 6), (52, true, 9), (53, true, 22), (55, true, 35), (56, true, 48), (60, true, 32), (61, true, 51), (63, true, 16), (64, true, 19), (65, true, 6), (66, true, 35), (68, true, 32), (70, true, 67), (71, true, 13), (72, true, 6), (73, true, 6), (74, true, 1), (75, true, 1), (76, true, 4), (77, true, 22), (78, true, 16), (80, true, 22), (81, true, 25), (82, true, 16), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 6), (88, true, 3), (90, true, 3), (91, true, 3), (92, true, 6), (93, true, 6), (94, true, 6), (95, true, 3), (96, true, 3), (97, true, 3), (98, true, 6), (99, true, 3), (101, true, 3), (102, true, 3), (103, true, 6), (104, true, 6), (105, true, 6), (106, true, 3), (107, true, 3), (108, true, 3), (110, true, 3), (113, false, 34), (114, true, 170), (115, false, 202), (117, false, 74), (118, false, 71)])
    (bcert := [(294, false, 11), (1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1196, false, 3), (1197, false, 3), (1198, false, 3), (1204, false, 3), (1220, false, 3), (1222, false, 3), (1224, false, 3), (1228, false, 3), (1230, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse2)
    (cert := [(0, true, 6), (3, true, 10), (4, true, 10), (5, true, 6), (6, true, 10), (7, true, 10), (12, true, 4), (16, true, 4), (18, true, 10), (20, true, 6), (26, true, 2), (27, true, 2), (29, true, 4), (30, true, 10), (31, true, 10), (33, true, 18), (35, true, 56), (36, true, 4), (40, true, 4), (43, true, 10), (45, true, 4), (50, true, 6), (51, true, 6), (55, true, 10), (56, true, 6), (58, true, 4), (62, true, 6), (66, true, 4), (67, true, 6), (68, true, 6), (70, true, 16), (72, true, 4), (79, true, 3), (80, true, 6), (81, true, 10), (82, true, 6), (83, true, 4), (111, true, 6), (112, false, 4), (113, false, 18), (114, true, 10), (115, false, 56), (118, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse2)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 2), (3, true, 8), (5, true, 5), (6, true, 7), (9, true, 2), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 1), (18, true, 6), (20, true, 6), (23, true, 6), (24, true, 7), (25, true, 6), (33, true, 21), (34, true, 1), (35, true, 19), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (43, true, 7), (44, true, 1), (46, true, 1), (48, true, 1), (49, true, 1), (50, true, 8), (51, true, 5), (52, true, 2), (55, true, 7), (57, true, 7), (59, true, 2), (61, true, 4), (62, true, 3), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 7), (68, true, 6), (69, true, 13), (71, true, 2), (73, true, 1), (76, true, 1), (77, true, 2), (78, true, 1), (79, true, 2), (80, true, 7), (81, true, 8), (82, true, 6), (84, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 1), (95, true, 1), (98, true, 1), (99, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 1), (105, true, 1), (106, true, 1), (108, true, 1), (110, true, 1), (111, true, 8), (113, false, 21), (114, true, 6), (115, false, 19), (117, true, 19)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1220, false, 1), (1222, false, 1), (1224, false, 1), (1228, false, 1), (1230, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

