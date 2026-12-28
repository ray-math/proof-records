import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse6)
    (cert := [(0, true, 1740), (3, true, 1940), (5, true, 2610), (6, true, 3000), (7, true, 2700), (8, true, 2700), (9, true, 2700), (10, true, 2700), (11, true, 1100), (13, true, 290), (14, true, 300), (15, true, 290), (16, true, 300), (17, true, 290), (19, true, 300), (20, true, 675), (21, true, 675), (22, true, 190), (23, true, 675), (24, true, 290), (25, true, 200), (26, true, 100), (27, true, 190), (28, true, 200), (30, true, 212), (31, true, 290), (32, true, 150), (33, true, 50), (35, true, 675), (36, true, 2198), (37, true, 675), (38, true, 190), (39, true, 675), (40, true, 100), (41, true, 190), (42, true, 2700), (43, true, 2025), (44, true, 200), (45, true, 290), (47, true, 2700), (48, true, 200), (49, true, 212), (51, true, 290), (52, true, 200), (54, true, 1450), (55, true, 1238), (56, true, 875), (57, true, 875), (58, true, 275), (60, true, 400), (61, true, 1625), (62, true, 190), (64, true, 875), (65, true, 475), (66, true, 2025), (68, true, 1350), (70, true, 212), (71, true, 290), (72, true, 200), (74, true, 212), (76, true, 290), (77, true, 200), (79, true, 212), (80, true, 212), (82, true, 1562), (83, true, 290), (84, true, 200), (85, true, 1060), (90, true, 212), (91, true, 463), (93, true, 1650), (94, true, 1650), (95, true, 2710), (96, true, 2710), (97, true, 1350), (98, true, 190), (99, true, 100), (100, true, 100), (101, true, 200), (102, true, 100), (103, true, 200), (104, true, 100), (105, true, 200), (106, true, 100), (107, true, 200), (108, true, 100), (109, true, 200), (110, true, 100), (111, true, 200), (112, true, 100), (113, true, 200), (114, true, 100), (115, true, 200), (116, true, 100), (117, true, 200), (118, true, 100), (119, true, 100), (120, true, 100), (121, true, 100), (123, true, 2198), (125, false, 1060), (126, true, 4725), (127, true, 2700), (128, true, 2688)])
    (bcert := [(1252, false, 100), (1253, false, 100), (1254, false, 100), (1256, false, 100), (1260, false, 100), (1262, false, 100), (1268, false, 100), (1284, false, 100), (1288, false, 100), (1316, false, 100), (1320, false, 100), (1348, false, 100), (1352, false, 100), (1380, false, 100), (1381, false, 100), (1382, false, 100), (1384, false, 100), (1388, false, 100), (1390, false, 100), (1396, false, 100), (1412, false, 100), (1416, false, 100), (1444, false, 100), (1448, false, 100), (1476, false, 100), (1480, false, 100), (1508, false, 100), (1509, false, 100), (1510, false, 100), (1512, false, 100), (1516, false, 100), (1518, false, 100), (1524, false, 100), (1540, false, 100), (1544, false, 100), (1572, false, 100), (1576, false, 100), (1604, false, 100), (1608, false, 100)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse6)
    (cert := [(0, true, 71), (1, true, 60), (2, true, 30), (3, true, 71), (4, true, 30), (5, true, 60), (6, true, 71), (7, true, 71), (8, true, 71), (9, true, 71), (10, true, 71), (11, true, 371), (12, true, 5), (13, true, 6), (15, true, 11), (17, true, 10), (18, true, 1), (20, true, 15), (21, true, 15), (22, true, 11), (23, true, 15), (24, true, 11), (27, true, 11), (29, true, 60), (31, true, 11), (34, true, 360), (35, true, 15), (37, true, 15), (38, true, 11), (39, true, 15), (41, true, 11), (46, true, 11), (49, true, 60), (50, true, 11), (53, true, 300), (56, true, 30), (57, true, 45), (59, true, 45), (60, true, 30), (62, true, 11), (63, true, 15), (65, true, 15), (66, true, 56), (67, true, 19), (68, true, 30), (69, true, 60), (71, true, 11), (73, true, 60), (75, true, 11), (78, true, 60), (80, true, 60), (81, true, 120), (83, true, 26), (86, true, 71), (87, true, 41), (88, true, 37), (89, true, 15), (92, true, 15), (94, true, 30), (95, true, 60), (96, true, 60), (97, true, 60), (98, true, 11), (122, true, 360), (125, true, 134), (126, false, 300)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
