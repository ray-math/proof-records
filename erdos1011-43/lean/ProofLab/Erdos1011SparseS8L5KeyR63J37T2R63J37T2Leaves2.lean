import ProofLab.Erdos1011SparseS8L5KeyR63J37T2R63J37T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse2)
    (cert := [(0, true, 184), (3, true, 679), (5, true, 72), (6, true, 36), (7, true, 123), (8, true, 56), (10, true, 72), (11, true, 24), (13, true, 8), (14, true, 8), (15, true, 36), (16, true, 36), (17, true, 8), (18, true, 36), (23, true, 8), (24, true, 132), (25, true, 723), (26, true, 36), (27, true, 599), (29, true, 36), (30, true, 176), (31, true, 88), (32, true, 132), (34, true, 9), (36, true, 44), (38, true, 124), (39, true, 72), (40, true, 108), (44, true, 9), (48, true, 56), (50, true, 48), (52, true, 124), (54, true, 108), (58, true, 32), (59, true, 40), (62, true, 9), (65, true, 9), (71, true, 18), (72, true, 63), (75, true, 96), (78, true, 104), (81, true, 96), (87, true, 9), (88, true, 27), (89, true, 176), (90, true, 176), (91, true, 72), (92, true, 148), (93, true, 8), (94, true, 8), (95, true, 44), (96, true, 52), (97, true, 104), (98, true, 52), (100, true, 96), (101, true, 104), (102, true, 96), (104, true, 44), (105, true, 96), (106, true, 8), (108, true, 52), (109, true, 44), (110, true, 8), (111, false, 160), (112, false, 9), (113, true, 132), (114, false, 599), (115, true, 687), (116, true, 124), (117, true, 264), (118, true, 132), (119, true, 72)])
    (bcert := [(1188, false, 104), (1189, false, 104), (1190, false, 104), (1192, false, 104), (1193, false, 104), (1196, false, 104), (1198, false, 104), (1204, false, 104), (1206, false, 104), (1208, false, 104), (1220, false, 104), (1221, false, 96), (1222, false, 96), (1224, false, 96), (1225, false, 96), (1236, false, 104), (1238, false, 96), (1240, false, 96), (1252, false, 52), (1253, false, 52), (1254, false, 52), (1256, false, 52), (1257, false, 52), (1260, false, 52), (1268, false, 52), (1270, false, 44), (1272, false, 52), (1284, false, 52), (1285, false, 44), (1286, false, 52), (1288, false, 44), (1289, false, 44), (1292, false, 8), (1300, false, 52), (1302, false, 44), (1304, false, 44), (1316, false, 8), (1317, false, 8), (1320, false, 8), (1321, false, 8), (1332, false, 8), (1336, false, 8), (1348, false, 8), (1364, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (8, true, 2), (9, true, 4), (15, true, 2), (16, true, 2), (18, true, 2), (25, true, 2), (26, true, 2), (29, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 54), (42, true, 9), (44, true, 2), (46, true, 4), (53, true, 6), (56, true, 9), (57, true, 2), (60, true, 4), (63, true, 6), (69, true, 6), (70, true, 2), (72, true, 1), (73, true, 9), (76, true, 2), (79, true, 1), (85, true, 3), (86, true, 3), (90, true, 2), (91, true, 2), (111, false, 9), (112, false, 6), (115, false, 54)])
    (bcert := [(166, false, 1), (172, false, 1), (180, false, 1), (230, false, 1), (236, false, 1), (244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse2)
    (cert := [(0, true, 5), (2, true, 4), (3, true, 5), (5, true, 4), (6, true, 18), (8, true, 4), (12, true, 1), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 14), (24, true, 4), (25, true, 2), (26, true, 2), (28, true, 31), (29, true, 2), (35, true, 4), (38, true, 32), (40, true, 2), (41, true, 2), (42, true, 2), (45, true, 4), (47, true, 29), (49, true, 1), (51, true, 4), (54, true, 3), (55, true, 3), (57, true, 4), (62, true, 4), (64, true, 1), (67, true, 4), (72, true, 8), (74, true, 1), (77, true, 3), (80, true, 1), (82, true, 1), (84, true, 2), (86, true, 2), (89, true, 5), (90, true, 19), (91, true, 4), (92, true, 2), (97, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 1), (105, true, 1), (107, true, 1), (111, false, 35), (112, false, 4), (113, true, 4), (114, true, 31), (115, true, 32), (116, false, 14)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1224, false, 1), (1225, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t2_sparse2)
    (cert := [(0, true, 27), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (8, true, 6), (15, true, 3), (16, true, 3), (18, true, 3), (20, true, 27), (21, true, 27), (22, true, 21), (24, true, 6), (25, true, 3), (26, true, 3), (28, true, 14), (29, true, 3), (35, true, 5), (38, true, 11), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 5), (47, true, 11), (51, true, 6), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 6), (61, true, 5), (66, true, 4), (68, true, 1), (70, true, 11), (77, true, 2), (83, true, 2), (86, true, 2), (87, true, 1), (89, true, 27), (90, true, 21), (91, true, 6), (111, false, 20), (112, false, 26), (113, true, 6), (114, true, 14), (115, true, 11), (116, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

