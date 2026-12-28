import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse25)
    (cert := [(0, true, 75), (1, true, 20), (2, true, 5), (3, true, 70), (4, true, 55), (5, true, 40), (8, true, 5), (10, true, 5), (13, true, 5), (14, true, 35), (15, true, 35), (16, true, 5), (17, true, 35), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (29, true, 5), (30, true, 70), (31, true, 70), (32, true, 5), (33, true, 5), (35, true, 5), (36, true, 15), (37, true, 30), (39, true, 70), (40, true, 70), (41, true, 5), (42, true, 70), (43, true, 35), (44, true, 140), (46, true, 35), (48, true, 35), (49, true, 5), (50, true, 5), (51, true, 5), (52, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (59, true, 5), (61, true, 5), (62, true, 5), (63, true, 70), (64, true, 5), (65, true, 5), (66, true, 5), (68, true, 5), (69, true, 39), (70, true, 39), (71, true, 27), (72, true, 39), (73, true, 39), (74, true, 27), (75, true, 5), (76, true, 4), (77, true, 74), (79, true, 40), (80, true, 40), (81, true, 25), (82, true, 70), (83, true, 5), (84, true, 70), (86, true, 5), (87, true, 5), (89, true, 5), (91, true, 5), (92, true, 5), (93, true, 70), (95, true, 5), (96, true, 5), (98, true, 5), (100, true, 5), (102, true, 70), (103, true, 5), (104, true, 70), (106, true, 5), (107, true, 35), (108, true, 75), (109, true, 75), (110, true, 75), (111, true, 75), (112, true, 75), (113, true, 50), (114, true, 5), (156, false, 5), (158, true, 70), (159, true, 185), (160, true, 70), (161, false, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse25)
    (cert := [(0, true, 137), (2, true, 66), (3, true, 54), (4, true, 10), (6, true, 75), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 2), (13, true, 6), (14, true, 25), (15, true, 25), (16, true, 4), (17, true, 25), (20, true, 8), (22, true, 4), (25, true, 8), (27, true, 4), (28, true, 75), (30, true, 125), (31, true, 50), (34, true, 8), (36, true, 48), (37, true, 58), (38, true, 33), (39, true, 129), (40, true, 129), (41, true, 4), (42, true, 129), (43, true, 25), (45, true, 129), (46, true, 25), (47, true, 23), (48, true, 25), (49, true, 4), (50, true, 4), (51, true, 8), (53, true, 4), (54, true, 8), (55, true, 4), (56, true, 4), (58, true, 8), (60, true, 4), (61, true, 8), (62, true, 4), (63, true, 50), (64, true, 4), (65, true, 8), (67, true, 4), (68, true, 8), (69, true, 33), (70, true, 33), (71, true, 9), (72, true, 33), (73, true, 10), (74, true, 32), (75, true, 4), (78, true, 50), (80, true, 29), (81, true, 46), (82, true, 50), (83, true, 4), (85, true, 50), (86, true, 4), (88, true, 8), (90, true, 4), (91, true, 8), (92, true, 4), (94, true, 50), (95, true, 4), (96, true, 2), (97, true, 6), (99, true, 4), (100, true, 8), (101, true, 25), (102, true, 25), (103, true, 4), (105, true, 50), (106, true, 4), (107, true, 25), (108, true, 133), (109, true, 133), (110, true, 137), (111, true, 137), (112, true, 141), (113, true, 50), (115, true, 4), (116, true, 4), (117, true, 8), (118, true, 4), (119, true, 8), (120, true, 4), (121, true, 8), (122, true, 4), (123, true, 4), (124, true, 4), (125, true, 8), (126, true, 4), (127, true, 8), (128, true, 4), (129, true, 4), (130, true, 8), (131, true, 4), (132, true, 8), (133, true, 4), (134, true, 4), (135, true, 8), (136, true, 4), (137, true, 8), (138, true, 4), (139, true, 4), (140, true, 4), (141, true, 8), (142, true, 4), (143, true, 8), (144, true, 4), (145, true, 4), (146, true, 8), (147, true, 4), (148, true, 8), (149, true, 4), (150, true, 4), (151, true, 4), (152, true, 4), (153, true, 4), (154, true, 4), (155, true, 75), (157, true, 23), (158, true, 125), (159, true, 397), (160, true, 129), (161, true, 129)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1320, false, 4), (1348, false, 4), (1352, false, 4), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1388, false, 4), (1390, false, 4), (1396, false, 4), (1412, false, 4), (1416, false, 4), (1444, false, 4), (1448, false, 4), (1476, false, 4), (1480, false, 4), (1508, false, 4), (1509, false, 4), (1512, false, 4), (1524, false, 4), (1540, false, 4), (1544, false, 4), (1572, false, 4), (1576, false, 4), (1604, false, 4), (1608, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
