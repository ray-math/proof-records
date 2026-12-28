import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse9)
    (cert := [(0, true, 10), (1, true, 6), (2, true, 96), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 4), (9, true, 4), (11, true, 2), (12, true, 2), (14, true, 3), (15, true, 3), (16, true, 4), (17, true, 3), (19, true, 4), (20, true, 4), (21, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (31, true, 6), (32, true, 4), (33, true, 4), (34, true, 4), (38, true, 3), (39, true, 3), (40, true, 97), (41, true, 93), (42, true, 3), (44, true, 10), (45, true, 5), (46, true, 6), (47, true, 100), (48, true, 91), (49, true, 9), (50, true, 4), (51, true, 90), (57, true, 7), (58, true, 2), (59, true, 6), (61, true, 6), (62, true, 4), (63, true, 4), (64, true, 4), (68, true, 6), (69, true, 4), (70, true, 4), (71, true, 4), (75, true, 6), (76, true, 6), (77, true, 4), (79, true, 3), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 6), (86, true, 4), (87, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (95, true, 4), (96, true, 4), (97, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (107, true, 4), (109, true, 4), (110, true, 4), (111, true, 4), (115, true, 4), (116, true, 4), (117, true, 4), (121, true, 4), (123, true, 4), (125, true, 4), (127, true, 100), (128, false, 96), (129, true, 190), (130, true, 82), (131, true, 15)])
    (bcert := [(1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1385, false, 4), (1388, false, 4), (1390, false, 4), (1396, false, 4), (1398, false, 4), (1400, false, 4), (1412, false, 4), (1413, false, 4), (1414, false, 4), (1416, false, 4), (1417, false, 4), (1428, false, 4), (1430, false, 4), (1432, false, 4), (1444, false, 4), (1445, false, 4), (1446, false, 4), (1448, false, 4), (1449, false, 4), (1460, false, 4), (1462, false, 4), (1464, false, 4), (1476, false, 4), (1477, false, 4), (1478, false, 4), (1480, false, 4), (1481, false, 4), (1492, false, 4), (1494, false, 4), (1496, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse9)
    (cert := [(0, true, 1), (2, true, 1), (8, true, 1), (10, true, 1), (13, true, 1), (18, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (42, true, 21), (43, true, 3), (47, true, 19), (52, true, 1), (53, true, 4), (54, true, 1), (55, true, 1), (56, true, 18), (60, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (78, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (86, true, 1), (88, true, 1), (92, true, 1), (93, true, 1), (94, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (104, true, 1), (105, true, 1), (106, true, 1), (108, true, 1), (112, true, 1), (113, true, 1), (114, true, 1), (118, true, 1), (119, true, 1), (120, true, 1), (122, true, 1), (123, true, 1), (124, true, 1), (126, true, 21), (127, true, 19), (128, true, 7), (129, false, 18), (130, false, 3)])
    (bcert := [(1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1385, false, 1), (1388, false, 1), (1389, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1416, false, 1), (1417, false, 1), (1420, false, 1), (1421, false, 1), (1422, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1448, false, 1), (1449, false, 1), (1452, false, 1), (1453, false, 1), (1454, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1), (1480, false, 1), (1481, false, 1), (1484, false, 1), (1485, false, 1), (1486, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
