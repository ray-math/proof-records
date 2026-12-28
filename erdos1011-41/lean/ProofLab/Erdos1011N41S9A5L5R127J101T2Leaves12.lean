import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse12)
    (cert := [(0, true, 14), (2, true, 18), (3, true, 9), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (11, true, 4), (14, true, 9), (15, true, 9), (16, true, 9), (18, true, 4), (22, true, 4), (26, true, 90), (30, true, 18), (31, true, 108), (32, true, 108), (33, true, 22), (38, true, 9), (39, true, 9), (40, true, 9), (41, true, 18), (42, true, 18), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 10), (48, true, 12), (51, true, 9), (52, true, 9), (53, true, 9), (54, true, 4), (55, true, 9), (56, true, 9), (57, true, 9), (58, true, 9), (61, true, 9), (62, true, 9), (63, true, 18), (65, true, 4), (66, true, 4), (67, true, 22), (73, true, 4), (74, true, 4), (75, true, 22), (81, true, 4), (82, true, 22), (84, true, 18), (85, true, 2), (86, true, 2), (88, true, 4), (89, true, 5), (91, true, 108), (92, true, 108), (95, true, 108), (121, false, 36), (122, true, 36), (123, false, 94), (124, true, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse12)
    (cert := [(0, true, 10), (1, true, 6), (3, true, 4), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 4), (10, true, 4), (12, true, 2), (13, true, 2), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (27, true, 6), (28, true, 6), (29, true, 6), (34, true, 5), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 6), (42, true, 78), (47, true, 3), (48, true, 1), (49, true, 1), (50, true, 85), (51, true, 2), (52, true, 7), (55, true, 2), (56, true, 7), (59, true, 5), (60, true, 5), (62, true, 75), (63, true, 6), (64, true, 4), (68, true, 3), (69, true, 2), (70, true, 4), (71, true, 4), (72, true, 4), (76, true, 1), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (83, true, 5), (86, true, 5), (87, true, 4), (89, true, 2), (90, true, 1), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 6), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 4), (108, true, 4), (109, true, 4), (110, true, 4), (111, true, 4), (112, true, 4), (113, true, 4), (114, true, 4), (115, true, 4), (116, true, 4), (117, true, 4), (119, true, 85), (120, true, 4), (121, false, 84), (122, true, 84), (123, true, 18)])
    (bcert := [(1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1385, false, 4), (1388, false, 4), (1389, false, 4), (1390, false, 4), (1396, false, 4), (1398, false, 4), (1412, false, 4), (1413, false, 4), (1414, false, 4), (1416, false, 4), (1417, false, 4), (1420, false, 4), (1421, false, 4), (1422, false, 4), (1444, false, 4), (1445, false, 4), (1446, false, 4), (1448, false, 4), (1449, false, 4), (1452, false, 4), (1453, false, 4), (1454, false, 4), (1476, false, 4), (1477, false, 4), (1478, false, 4), (1480, false, 4), (1481, false, 4), (1484, false, 4), (1485, false, 4), (1486, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
