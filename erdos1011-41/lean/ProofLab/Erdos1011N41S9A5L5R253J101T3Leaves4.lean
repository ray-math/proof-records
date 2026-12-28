import ProofLab.Erdos1011N41S9A5L5R253J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse4)
    (cert := [(0, true, 77), (6, true, 54), (8, true, 48), (12, true, 48), (13, true, 53), (15, true, 18), (16, true, 18), (17, true, 12), (18, true, 5), (19, true, 12), (20, true, 7), (21, true, 5), (22, true, 5), (23, true, 12), (24, true, 12), (25, true, 5), (26, true, 12), (27, true, 18), (28, true, 12), (29, true, 41), (30, true, 12), (31, true, 5), (32, true, 12), (33, true, 12), (34, true, 5), (35, true, 41), (36, true, 29), (37, true, 41), (38, true, 12), (39, true, 5), (40, true, 12), (41, true, 12), (42, true, 5), (43, true, 41), (44, true, 29), (45, true, 41), (46, true, 12), (47, true, 5), (48, true, 11), (49, true, 1), (50, true, 12), (51, true, 5), (52, true, 41), (53, true, 29), (54, true, 41), (55, true, 24), (56, true, 60), (57, true, 98), (59, true, 54), (60, true, 18), (61, true, 35), (62, true, 65), (64, true, 35), (65, true, 5), (66, true, 5), (67, true, 48), (68, true, 694), (69, true, 95), (70, true, 12), (71, true, 117), (72, true, 57), (75, true, 5), (76, true, 5), (77, true, 12), (78, true, 36), (80, true, 5), (81, true, 5), (82, true, 12), (83, true, 731), (84, true, 54), (86, true, 5), (88, true, 36), (89, true, 671), (90, true, 48), (91, true, 29), (92, true, 1), (93, true, 4), (94, true, 5), (95, true, 5), (96, true, 5), (97, true, 5), (98, true, 29), (99, true, 29), (100, true, 29), (101, true, 5), (102, true, 5), (103, true, 1), (104, true, 4), (105, true, 5), (106, true, 5), (107, true, 29), (108, true, 29), (109, true, 29), (110, true, 5), (111, true, 5), (112, true, 29), (113, true, 18), (114, true, 77), (115, true, 77), (116, true, 89), (117, true, 89), (118, true, 89), (119, true, 36), (120, true, 12), (121, true, 5), (122, true, 12), (123, true, 5), (124, true, 12), (125, true, 5), (126, true, 12), (127, true, 5), (128, true, 5), (129, true, 29), (130, true, 5), (131, true, 5), (132, true, 29), (133, true, 5), (134, true, 5), (135, true, 29), (136, true, 5), (137, true, 5), (138, true, 12), (139, true, 5), (140, true, 5), (141, true, 12), (142, true, 5), (143, true, 5), (144, true, 12), (145, true, 5), (146, true, 12), (147, true, 12), (148, true, 29), (149, true, 5), (150, true, 5), (151, true, 5), (152, true, 5), (153, true, 5), (154, true, 29), (155, true, 29), (156, true, 29), (157, true, 5), (158, true, 5), (159, true, 5), (160, true, 5), (161, true, 5), (162, true, 29), (163, true, 29), (164, true, 29), (165, true, 5), (166, true, 5), (167, true, 29), (168, true, 12), (169, true, 12), (170, true, 12), (171, true, 5), (172, true, 12), (173, true, 46), (174, false, 35), (175, true, 837), (176, false, 683), (177, true, 24), (178, true, 60), (179, true, 117), (180, false, 57), (181, true, 80), (182, true, 713)])
    (bcert := [(1126, false, 12), (1134, false, 12), (1142, false, 12), (1158, false, 12), (1190, false, 12), (1222, false, 12), (1254, false, 12), (1262, false, 12), (1270, false, 12), (1380, false, 12), (1381, false, 12), (1382, false, 12), (1384, false, 12), (1388, false, 12), (1389, false, 7), (1396, false, 12), (1412, false, 12), (1414, false, 12), (1416, false, 12), (1420, false, 7), (1444, false, 12), (1446, false, 12), (1448, false, 12), (1452, false, 7), (1476, false, 12), (1478, false, 12), (1480, false, 12), (1484, false, 7), (1508, false, 12), (1509, false, 7), (1512, false, 7), (1516, false, 12), (1517, false, 7), (1540, false, 7), (1544, false, 7), (1548, false, 7), (1572, false, 7), (1576, false, 7), (1580, false, 7), (1604, false, 7), (1608, false, 7), (1612, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse4)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (7, true, 1), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 2), (14, true, 2), (15, true, 1), (16, true, 1), (27, true, 1), (55, true, 2), (57, true, 1), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 1), (63, true, 2), (68, true, 1), (69, true, 2), (73, true, 2), (74, true, 2), (79, true, 2), (83, true, 1), (85, true, 3), (87, true, 1), (88, true, 1), (89, true, 2), (90, true, 2), (113, true, 1), (117, true, 2), (118, true, 2), (175, true, 3), (176, false, 2), (177, true, 2), (180, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
