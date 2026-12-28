import ProofLab.Erdos1011N41S8L5R63J37T3Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse33)
    (cert := [(0, true, 60), (1, true, 46), (2, true, 56), (5, true, 48), (6, true, 5), (7, true, 46), (12, true, 6), (13, true, 10), (14, true, 1), (16, true, 1), (17, true, 1), (20, true, 2), (21, true, 54), (23, true, 54), (24, true, 54), (26, true, 6), (29, true, 8), (31, true, 255), (33, true, 1), (36, true, 1), (38, true, 6), (39, true, 1), (40, true, 52), (41, true, 57), (42, true, 55), (45, true, 46), (47, true, 6), (49, true, 6), (50, true, 2), (51, true, 4), (52, true, 2), (54, true, 6), (55, true, 2), (56, true, 52), (58, true, 47), (61, true, 46), (63, true, 47), (66, true, 6), (67, true, 2), (68, true, 47), (70, true, 2), (71, true, 2), (74, true, 46), (75, true, 2), (76, true, 32), (77, true, 14), (78, true, 92), (80, true, 6), (82, true, 7), (83, true, 6), (85, true, 4), (87, true, 8), (88, true, 5), (89, true, 1), (91, true, 22), (92, true, 62), (93, true, 60), (94, true, 46), (96, true, 4), (100, true, 2), (103, true, 6), (105, true, 8), (107, true, 6), (108, true, 6), (109, true, 6), (110, true, 6), (111, true, 2), (112, true, 6), (113, true, 2), (116, true, 6), (117, true, 2), (119, true, 2), (122, true, 6), (123, true, 6), (124, true, 6), (125, true, 4), (126, true, 8), (127, true, 4), (128, true, 4), (130, true, 4), (132, true, 4), (133, true, 2), (135, true, 2), (138, true, 52), (140, false, 255), (141, true, 164), (142, true, 54), (143, true, 62)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 2), (1196, false, 4), (1204, false, 4), (1208, false, 2), (1220, false, 4), (1221, false, 4), (1224, false, 2), (1225, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 2), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1285, false, 4), (1288, false, 2), (1289, false, 2), (1316, false, 4), (1317, false, 2), (1318, false, 4), (1320, false, 2), (1348, false, 2), (1349, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse33_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(324, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(324, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse33)
    (cert := [(0, true, 15), (2, true, 37), (3, true, 18), (4, true, 11), (5, true, 28), (6, true, 18), (7, true, 20), (8, true, 26), (9, true, 14), (10, true, 32), (11, true, 11), (13, true, 6), (15, true, 50), (18, true, 4), (19, true, 53), (21, true, 16), (22, true, 31), (23, true, 100), (25, true, 8), (27, true, 1), (28, true, 2), (30, true, 5), (32, true, 369), (34, true, 654), (35, true, 46), (37, true, 1), (43, true, 46), (44, true, 46), (46, true, 92), (48, true, 8), (53, true, 2), (54, true, 3), (56, true, 395), (57, true, 345), (58, true, 36), (59, true, 10), (60, true, 50), (62, true, 100), (63, true, 36), (64, true, 10), (65, true, 1), (68, true, 21), (69, true, 25), (71, true, 8), (72, true, 21), (73, true, 99), (76, true, 96), (79, true, 146), (81, true, 54), (84, true, 4), (86, true, 5), (88, true, 54), (90, true, 23), (92, true, 26), (94, true, 20), (95, true, 1), (96, true, 4), (97, true, 4), (98, true, 3), (99, true, 6), (101, true, 7), (102, true, 7), (104, true, 1), (105, true, 2), (106, true, 4), (109, true, 7), (112, true, 5), (114, true, 3), (115, true, 7), (117, true, 7), (118, true, 6), (120, true, 3), (121, true, 7), (123, true, 7), (125, true, 4), (126, true, 5), (127, true, 7), (129, true, 4), (130, true, 1), (131, true, 3), (134, true, 1), (136, true, 3), (137, true, 4), (138, true, 395), (139, false, 392), (140, true, 369), (141, false, 654), (143, false, 67)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 3), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1220, false, 4), (1222, false, 3), (1228, false, 3), (1230, false, 3), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1317, false, 1), (1318, false, 4), (1324, false, 4), (1326, false, 4), (1348, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse33_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
