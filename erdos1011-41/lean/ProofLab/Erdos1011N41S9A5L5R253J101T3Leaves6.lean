import ProofLab.Erdos1011N41S9A5L5R253J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse6)
    (cert := [(0, true, 66), (2, true, 10), (3, true, 6), (5, true, 57), (6, true, 54), (7, true, 50), (8, true, 52), (11, true, 1), (12, true, 1), (13, true, 8), (14, true, 4), (15, true, 8), (16, true, 4), (19, true, 8), (20, true, 4), (21, true, 1), (22, true, 2), (23, true, 12), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 12), (28, true, 10), (29, true, 2), (30, true, 4), (31, true, 6), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 2), (36, true, 2), (37, true, 12), (38, true, 12), (39, true, 10), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 2), (44, true, 2), (45, true, 12), (46, true, 12), (47, true, 10), (48, true, 4), (49, true, 4), (50, true, 4), (52, true, 56), (53, true, 56), (54, true, 1), (55, true, 4), (57, true, 53), (58, true, 1), (59, true, 61), (60, true, 64), (65, true, 4), (66, true, 8), (67, true, 52), (68, true, 56), (69, true, 4), (71, true, 4), (72, true, 4), (73, true, 8), (74, true, 4), (81, true, 52), (82, true, 4), (83, true, 4), (84, true, 6), (85, true, 2), (86, true, 4), (87, true, 1), (88, true, 53), (90, true, 8), (91, true, 2), (92, true, 64), (93, true, 59), (94, true, 61), (95, true, 2), (96, true, 8), (97, true, 8), (98, true, 8), (99, true, 2), (100, true, 2), (101, true, 4), (102, true, 2), (103, true, 8), (104, true, 8), (105, true, 10), (106, true, 2), (107, true, 4), (108, true, 2), (109, true, 8), (110, true, 2), (111, true, 1), (113, true, 25), (114, true, 68), (115, true, 68), (116, true, 66), (117, true, 66), (118, true, 68), (119, true, 52), (120, true, 4), (121, true, 4), (122, true, 4), (123, true, 4), (124, true, 4), (125, true, 4), (126, true, 4), (127, true, 4), (128, true, 6), (129, true, 4), (130, true, 6), (131, true, 4), (132, true, 6), (133, true, 4), (134, true, 4), (135, true, 4), (136, true, 4), (137, true, 4), (138, true, 4), (139, true, 4), (140, true, 4), (141, true, 4), (142, true, 4), (143, true, 6), (144, true, 2), (145, true, 4), (146, true, 2), (147, true, 4), (148, true, 4), (149, true, 6), (150, true, 2), (151, true, 4), (152, true, 2), (153, true, 4), (154, true, 2), (155, true, 2), (156, true, 2), (157, true, 2), (158, true, 2), (159, true, 4), (160, true, 2), (161, true, 72), (162, false, 4), (163, true, 108), (164, true, 184), (165, true, 56), (166, true, 56)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1190, false, 2), (1222, false, 2), (1254, false, 2), (1262, false, 2), (1270, false, 2), (1380, false, 4), (1381, false, 4), (1382, false, 2), (1384, false, 4), (1385, false, 2), (1388, false, 4), (1396, false, 4), (1400, false, 2), (1412, false, 4), (1413, false, 4), (1414, false, 2), (1416, false, 2), (1417, false, 2), (1444, false, 4), (1445, false, 4), (1446, false, 2), (1448, false, 2), (1449, false, 2), (1476, false, 4), (1477, false, 4), (1478, false, 2), (1480, false, 2), (1481, false, 2), (1508, false, 4), (1509, false, 2), (1510, false, 2), (1512, false, 2), (1516, false, 2), (1524, false, 2), (1540, false, 2), (1541, false, 2), (1572, false, 2), (1573, false, 2), (1604, false, 2), (1605, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 3 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t3_sparse6)
    (cert := [(0, true, 1), (1, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (17, true, 1), (18, true, 1), (51, true, 9), (56, true, 1), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 2), (63, true, 1), (64, true, 1), (70, true, 2), (75, true, 2), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 4), (88, true, 1), (89, true, 1), (112, true, 1), (114, true, 1), (116, true, 1), (119, true, 1), (162, true, 2), (163, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
