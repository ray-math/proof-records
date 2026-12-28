import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse17)
    (cert := [(0, true, 66), (1, true, 69), (2, true, 62), (3, true, 8), (4, true, 12), (5, true, 8), (6, true, 12), (7, true, 12), (8, true, 8), (9, true, 2), (10, true, 10), (11, true, 27), (12, true, 27), (13, true, 6), (14, true, 2), (15, true, 27), (16, true, 4), (17, true, 12), (18, true, 4), (19, true, 12), (20, true, 4), (21, true, 8), (22, true, 4), (23, true, 12), (24, true, 4), (25, true, 12), (26, true, 4), (27, true, 8), (28, true, 230), (30, true, 58), (31, true, 288), (32, true, 4), (33, true, 12), (39, true, 62), (40, true, 62), (41, true, 288), (42, true, 8), (43, true, 27), (44, true, 27), (45, true, 27), (46, true, 12), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 12), (51, true, 8), (52, true, 4), (53, true, 12), (54, true, 12), (55, true, 54), (56, true, 6), (57, true, 6), (58, true, 8), (59, true, 4), (60, true, 21), (61, true, 39), (62, true, 21), (63, true, 16), (64, true, 39), (65, true, 42), (66, true, 8), (67, true, 5), (68, true, 14), (69, true, 35), (70, true, 39), (71, true, 35), (72, true, 7), (73, true, 54), (74, true, 16), (75, true, 4), (76, true, 12), (77, true, 70), (78, true, 4), (79, true, 12), (80, true, 4), (81, true, 8), (82, true, 16), (83, true, 4), (84, true, 12), (85, true, 70), (86, true, 4), (87, true, 12), (88, true, 4), (89, true, 8), (90, true, 12), (91, true, 70), (92, true, 4), (93, true, 36), (94, true, 30), (95, true, 2), (96, true, 2), (97, true, 12), (98, true, 15), (99, true, 296), (100, true, 296), (101, true, 62), (102, true, 74), (103, true, 304), (104, true, 54), (105, true, 8), (106, true, 8), (107, true, 4), (108, true, 4), (109, true, 12), (110, true, 4), (111, true, 8), (112, true, 4), (113, true, 4), (114, true, 12), (115, true, 4), (116, true, 8), (117, true, 4), (118, true, 4), (119, true, 12), (120, true, 4), (121, true, 8), (122, true, 8), (123, true, 4), (124, true, 8), (125, true, 4), (126, true, 8), (127, true, 4), (128, true, 4), (129, true, 8), (130, true, 4), (131, true, 4), (132, true, 4), (133, true, 4), (134, true, 12), (135, true, 4), (136, true, 8), (137, true, 4), (138, true, 4), (139, true, 4), (140, true, 4), (141, true, 12), (142, true, 4), (143, true, 8), (144, true, 4), (145, true, 4), (146, true, 4), (147, true, 4), (148, true, 4), (149, true, 8), (150, true, 4), (151, true, 4), (152, false, 242), (153, false, 4), (154, false, 66), (155, false, 4), (156, true, 412), (157, true, 334)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1320, false, 4), (1348, false, 4), (1352, false, 4), (1380, false, 8), (1381, false, 8), (1382, false, 8), (1384, false, 8), (1388, false, 8), (1390, false, 8), (1396, false, 8), (1398, false, 8), (1400, false, 4), (1412, false, 8), (1416, false, 8), (1428, false, 4), (1432, false, 4), (1444, false, 8), (1448, false, 8), (1460, false, 4), (1464, false, 4), (1476, false, 8), (1480, false, 8), (1492, false, 4), (1496, false, 4), (1508, false, 4), (1510, false, 4), (1512, false, 4), (1516, false, 4), (1518, false, 4), (1524, false, 4), (1526, false, 4), (1540, false, 4), (1544, false, 4), (1572, false, 4), (1576, false, 4), (1604, false, 4), (1608, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse17)
    (cert := [(29, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (103, true, 1), (153, false, 1), (155, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
