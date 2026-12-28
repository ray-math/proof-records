import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse4)
    (cert := [(0, true, 12), (1, true, 35), (4, true, 4), (5, true, 27), (6, true, 9), (7, true, 4), (9, true, 35), (10, true, 26), (11, true, 73), (12, true, 26), (13, true, 26), (14, true, 35), (15, true, 5), (16, true, 26), (17, true, 5), (18, true, 26), (19, true, 5), (20, true, 26), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 17), (26, true, 5), (27, true, 23), (28, true, 5), (29, true, 23), (30, true, 4), (32, true, 5), (33, true, 23), (34, true, 44), (35, true, 2), (37, true, 2), (38, true, 20), (39, true, 327), (40, true, 75), (42, true, 328), (43, true, 319), (44, true, 47), (46, true, 5), (47, true, 23), (48, true, 5), (49, true, 23), (50, true, 4), (51, true, 5), (52, true, 19), (53, true, 4), (54, true, 6), (57, true, 6), (60, true, 2), (63, true, 2), (64, true, 2), (65, true, 6), (67, true, 21), (69, true, 4), (71, true, 5), (72, true, 23), (73, true, 4), (75, true, 5), (76, true, 23), (78, true, 4), (80, true, 4), (82, true, 8), (85, true, 7), (86, true, 23), (88, true, 1), (89, true, 1), (90, true, 2), (91, true, 30), (92, true, 30), (93, true, 13), (94, true, 13), (95, true, 4), (96, true, 2), (97, true, 17), (98, true, 3), (99, true, 3), (100, true, 6), (101, true, 3), (102, true, 6), (103, true, 3), (104, true, 6), (105, true, 3), (106, true, 6), (107, true, 3), (108, true, 6), (109, true, 3), (110, true, 6), (111, true, 3), (112, true, 6), (113, true, 3), (114, true, 6), (115, true, 3), (116, true, 6), (117, true, 3), (118, true, 3), (119, true, 3), (120, true, 3), (121, true, 402), (122, true, 44), (123, false, 336), (124, false, 22), (125, false, 47), (126, true, 326)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1284, false, 3), (1288, false, 3), (1316, false, 3), (1320, false, 3), (1348, false, 3), (1352, false, 3), (1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1388, false, 3), (1390, false, 3), (1396, false, 3), (1412, false, 3), (1416, false, 3), (1444, false, 3), (1448, false, 3), (1476, false, 3), (1480, false, 3), (1508, false, 3), (1509, false, 3), (1510, false, 3), (1512, false, 3), (1516, false, 3), (1518, false, 3), (1524, false, 3), (1540, false, 3), (1544, false, 3), (1572, false, 3), (1576, false, 3), (1604, false, 3), (1608, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse4)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (5, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (21, true, 5), (22, true, 5), (24, true, 5), (30, true, 5), (31, true, 5), (35, true, 5), (36, true, 60), (37, true, 5), (41, true, 20), (45, true, 5), (50, true, 10), (54, true, 6), (55, true, 6), (56, true, 3), (57, true, 1), (58, true, 6), (59, true, 8), (61, true, 6), (62, true, 11), (64, true, 5), (66, true, 15), (68, true, 10), (70, true, 10), (74, true, 10), (77, true, 5), (79, true, 5), (81, true, 10), (83, true, 20), (84, true, 5), (87, true, 5), (90, true, 5), (92, true, 5), (93, true, 5), (95, true, 5), (125, true, 5), (126, false, 25), (127, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
