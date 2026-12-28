import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse22)
    (cert := [(0, true, 670), (1, true, 30), (3, true, 520), (4, true, 510), (5, true, 510), (6, true, 510), (7, true, 120), (9, true, 40), (10, true, 120), (11, true, 40), (12, true, 120), (13, true, 40), (15, true, 67), (16, true, 67), (17, true, 67), (19, true, 80), (20, true, 40), (21, true, 80), (23, true, 40), (24, true, 80), (27, true, 590), (28, true, 590), (29, true, 590), (30, true, 510), (31, true, 80), (32, true, 10), (33, true, 30), (34, true, 1530), (36, true, 67), (37, true, 67), (38, true, 603), (39, true, 483), (41, true, 67), (42, true, 630), (43, true, 563), (45, true, 80), (46, true, 80), (47, true, 80), (51, true, 80), (52, true, 80), (53, true, 80), (57, true, 510), (59, true, 80), (60, true, 80), (61, true, 20), (62, true, 60), (66, true, 215), (68, true, 362), (69, true, 483), (71, true, 94), (72, true, 80), (73, true, 134), (75, true, 483), (77, true, 94), (78, true, 134), (80, true, 40), (82, true, 510), (85, true, 80), (86, true, 80), (87, true, 80), (89, true, 40), (91, true, 40), (92, true, 40), (94, true, 510), (97, true, 80), (98, true, 80), (99, true, 80), (101, true, 40), (103, true, 40), (104, true, 40), (106, true, 510), (108, true, 390), (109, true, 120), (110, true, 80), (112, true, 10), (113, true, 30), (114, true, 67), (116, true, 188), (117, true, 670), (118, true, 670), (119, true, 670), (120, true, 670), (121, true, 670), (122, true, 510), (124, true, 40), (125, true, 80), (126, true, 40), (127, true, 80), (128, true, 40), (129, true, 80), (130, true, 40), (131, true, 80), (132, true, 80), (133, true, 80), (134, true, 80), (135, true, 80), (136, true, 80), (137, true, 80), (138, true, 80), (139, true, 80), (140, true, 80), (141, true, 80), (142, true, 40), (143, true, 80), (144, true, 80), (145, true, 80), (146, true, 40), (147, true, 40), (148, true, 40), (149, true, 80), (150, true, 80), (151, true, 80), (152, true, 40), (153, true, 40), (154, true, 40), (155, true, 80), (156, true, 40), (157, true, 40), (158, true, 40), (159, true, 40), (160, true, 40), (161, true, 80), (162, false, 80), (163, true, 1086), (164, true, 1770), (166, false, 1530), (168, true, 1193)])
    (bcert := [(1252, false, 40), (1253, false, 40), (1254, false, 40), (1256, false, 40), (1257, false, 40), (1260, false, 40), (1268, false, 40), (1284, false, 40), (1285, false, 40), (1288, false, 40), (1289, false, 40), (1316, false, 40), (1317, false, 40), (1320, false, 40), (1321, false, 40), (1348, false, 40), (1349, false, 40), (1352, false, 40), (1353, false, 40), (1380, false, 40), (1381, false, 40), (1382, false, 40), (1384, false, 40), (1385, false, 40), (1388, false, 40), (1390, false, 40), (1396, false, 40), (1398, false, 40), (1412, false, 40), (1413, false, 40), (1414, false, 40), (1416, false, 40), (1417, false, 40), (1444, false, 40), (1445, false, 40), (1446, false, 40), (1448, false, 40), (1449, false, 40), (1476, false, 40), (1477, false, 40), (1478, false, 40), (1480, false, 40), (1481, false, 40), (1508, false, 40), (1510, false, 40)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse22)
    (cert := [(0, true, 15), (2, true, 10), (3, true, 15), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 5), (11, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (20, true, 5), (22, true, 5), (24, true, 9), (25, true, 15), (26, true, 15), (27, true, 15), (30, true, 6), (32, true, 5), (35, true, 10), (36, true, 5), (37, true, 5), (40, true, 115), (44, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (58, true, 6), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 10), (69, true, 5), (70, true, 10), (74, true, 10), (76, true, 20), (79, true, 15), (81, true, 5), (83, true, 2), (84, true, 4), (88, true, 5), (90, true, 5), (93, true, 5), (95, true, 2), (96, true, 4), (100, true, 5), (102, true, 5), (105, true, 5), (107, true, 6), (108, true, 6), (111, true, 5), (114, true, 1), (115, true, 4), (117, true, 15), (118, true, 15), (119, true, 15), (120, true, 15), (121, true, 15), (123, true, 5), (161, true, 39), (164, true, 15), (166, true, 10), (167, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
