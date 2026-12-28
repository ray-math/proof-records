import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse2)
    (cert := [(0, true, 147), (1, true, 156), (2, true, 45), (3, true, 126), (4, true, 81), (5, true, 159), (6, true, 9), (7, true, 30), (8, true, 12), (9, true, 12), (10, true, 50), (11, true, 21), (12, true, 12), (13, true, 21), (14, true, 12), (15, true, 21), (16, true, 12), (17, true, 12), (18, true, 71), (19, true, 12), (20, true, 21), (21, true, 12), (22, true, 21), (23, true, 67), (24, true, 4), (25, true, 12), (26, true, 25), (27, true, 46), (28, true, 12), (29, true, 71), (30, true, 117), (31, true, 117), (32, true, 113), (33, true, 12), (34, true, 21), (35, true, 12), (36, true, 134), (37, true, 2172), (38, true, 9), (39, true, 9), (40, true, 126), (42, true, 21), (43, true, 1333), (44, true, 9), (45, true, 9), (46, true, 80), (47, true, 9), (48, true, 18), (49, true, 9), (50, true, 21), (51, true, 30), (52, true, 21), (53, true, 126), (54, true, 30), (55, true, 135), (56, true, 147), (57, true, 30), (58, true, 110), (59, true, 135), (60, true, 147), (61, true, 30), (65, true, 30), (66, true, 30), (67, true, 110), (68, true, 30), (69, true, 101), (70, true, 386), (71, true, 30), (72, true, 39), (73, true, 30), (74, true, 30), (75, true, 30), (76, true, 30), (77, true, 30), (78, true, 30), (79, true, 110), (80, true, 30), (81, true, 30), (82, true, 30), (83, true, 110), (84, true, 30), (85, true, 101), (86, true, 386), (87, true, 30), (88, true, 39), (89, true, 30), (90, true, 30), (91, true, 30), (92, true, 30), (93, true, 101), (94, true, 135), (95, true, 15), (96, true, 126), (97, true, 101), (98, true, 386), (99, true, 135), (100, true, 141), (101, true, 9), (102, true, 21), (103, true, 138), (104, true, 138), (105, true, 30), (106, true, 101), (107, true, 386), (108, true, 30), (109, true, 377), (110, true, 30), (111, true, 30), (112, true, 71), (113, true, 67), (114, true, 147), (115, true, 156), (116, true, 117), (117, true, 12), (118, true, 9), (119, true, 9), (120, true, 9), (121, true, 9), (122, true, 9), (123, true, 9), (124, true, 9), (125, true, 9), (126, true, 9), (127, true, 9), (128, true, 9), (129, true, 9), (130, true, 9), (131, true, 9), (132, true, 18), (133, true, 9), (134, true, 9), (135, true, 18), (136, true, 9), (137, true, 18), (138, true, 18), (139, true, 27), (140, true, 18), (141, true, 18), (142, true, 18), (143, true, 27), (144, true, 18), (145, true, 18), (146, true, 27), (147, true, 18), (148, true, 27), (149, true, 18), (150, true, 18), (151, true, 18), (152, true, 18), (153, true, 18), (154, true, 18), (155, true, 27), (156, true, 18), (157, true, 18), (158, true, 18), (159, true, 27), (160, true, 18), (161, true, 18), (162, true, 27), (163, true, 18), (164, true, 27), (165, true, 18), (166, true, 18), (167, true, 18), (168, true, 18), (169, true, 18), (170, true, 18), (171, true, 27), (172, true, 18), (173, true, 18), (174, true, 18), (175, true, 27), (176, true, 18), (177, true, 18), (178, true, 18), (179, true, 18), (180, true, 9), (181, true, 9), (182, true, 9), (183, true, 9), (184, false, 21), (186, false, 134), (187, false, 2172), (189, false, 1333), (191, true, 126), (192, true, 126), (193, true, 282), (194, true, 282)])
    (bcert := [(1188, false, 9), (1189, false, 9), (1190, false, 9), (1192, false, 9), (1196, false, 9), (1198, false, 9), (1204, false, 9), (1206, false, 9), (1220, false, 9), (1224, false, 9), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1260, false, 9), (1262, false, 9), (1268, false, 9), (1270, false, 9), (1284, false, 9), (1288, false, 9), (1316, false, 9), (1317, false, 9), (1318, false, 9), (1320, false, 9), (1324, false, 9), (1326, false, 9), (1332, false, 9), (1334, false, 9), (1348, false, 9), (1352, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(438, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse2)
    (cert := [(41, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (188, false, 1), (190, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
