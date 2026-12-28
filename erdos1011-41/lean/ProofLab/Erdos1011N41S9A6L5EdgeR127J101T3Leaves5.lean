import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse5)
    (cert := [(0, true, 24), (2, true, 28), (4, true, 20), (5, true, 24), (7, true, 20), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 22), (12, true, 114), (13, true, 28), (14, true, 4), (15, true, 4), (17, true, 8), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 8), (23, true, 1), (24, true, 1), (26, true, 1), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 6), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 6), (40, true, 2), (42, true, 1), (43, true, 20), (44, true, 1), (46, true, 23), (47, true, 23), (48, true, 1), (49, true, 2), (50, true, 24), (51, true, 113), (52, true, 2), (54, true, 92), (56, true, 6), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 6), (65, true, 2), (67, true, 22), (68, true, 22), (69, true, 21), (72, true, 21), (75, true, 2), (77, true, 21), (81, true, 2), (83, true, 2), (84, true, 2), (87, true, 2), (88, true, 6), (89, true, 2), (91, true, 2), (94, true, 20), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 6), (101, true, 1), (102, true, 9), (103, true, 24), (104, true, 28), (105, true, 24), (106, true, 24), (107, true, 20), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 6), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 6), (121, true, 2), (122, true, 2), (123, true, 2), (124, true, 2), (125, true, 6), (126, true, 2), (127, true, 2), (128, true, 2), (129, true, 2), (130, true, 2), (131, true, 2), (132, true, 6), (133, true, 2), (134, true, 2), (135, true, 2), (136, true, 2), (137, true, 6), (138, true, 2), (139, true, 2), (140, true, 2), (141, true, 2), (142, true, 2), (143, true, 2), (144, true, 6), (145, true, 2), (146, true, 2), (147, true, 2), (148, true, 2), (149, true, 2), (151, true, 20), (153, false, 2), (154, true, 137), (155, false, 94), (156, true, 46), (157, true, 44)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1286, false, 2), (1288, false, 2), (1292, false, 2), (1294, false, 2), (1316, false, 2), (1317, false, 2), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1390, false, 2), (1396, false, 2), (1412, false, 2), (1414, false, 2), (1416, false, 2), (1420, false, 2), (1422, false, 2), (1444, false, 2), (1445, false, 2), (1508, false, 2), (1509, false, 2), (1510, false, 2), (1512, false, 2), (1516, false, 2), (1518, false, 2), (1524, false, 2), (1540, false, 2), (1542, false, 2), (1544, false, 2), (1548, false, 2), (1550, false, 2), (1572, false, 2), (1573, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse5)
    (cert := [(0, true, 31), (1, true, 30), (2, true, 31), (3, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 31), (9, true, 31), (10, true, 31), (11, true, 31), (12, true, 31), (13, true, 108), (14, true, 1), (16, true, 1), (20, true, 1), (23, true, 15), (24, true, 15), (25, true, 1), (26, true, 15), (27, true, 1), (29, true, 1), (34, true, 30), (36, true, 1), (41, true, 180), (42, true, 15), (44, true, 15), (45, true, 1), (48, true, 15), (49, true, 1), (50, true, 1), (53, true, 1), (55, true, 1), (59, true, 30), (61, true, 1), (66, true, 150), (69, true, 15), (70, true, 15), (71, true, 15), (73, true, 45), (74, true, 1), (75, true, 15), (76, true, 15), (77, true, 16), (78, true, 16), (79, true, 13), (80, true, 30), (82, true, 30), (83, true, 1), (85, true, 30), (86, true, 1), (90, true, 30), (92, true, 30), (93, true, 60), (96, true, 16), (100, true, 15), (104, true, 30), (105, true, 30), (107, true, 30), (108, true, 1), (150, true, 180), (153, false, 15), (154, true, 1), (155, true, 1), (156, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
