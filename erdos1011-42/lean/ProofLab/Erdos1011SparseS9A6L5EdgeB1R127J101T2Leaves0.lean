import ProofLab.Erdos1011SparseS9A6L5EdgeB1R127J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 4), (11, true, 4), (13, true, 4), (14, true, 2), (15, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 2), (37, true, 34), (42, true, 2), (48, true, 6), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (64, true, 4), (65, true, 2), (68, true, 6), (73, true, 6), (78, true, 6), (80, true, 2), (81, true, 4), (84, true, 12), (92, true, 3), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (123, false, 2), (124, false, 2), (126, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 1), (7, true, 2), (8, true, 3), (9, true, 2), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 2), (16, true, 9), (24, true, 1), (25, true, 1), (26, true, 1), (31, true, 2), (35, true, 1), (38, true, 12), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (49, true, 2), (52, true, 10), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (60, true, 2), (63, true, 2), (64, true, 2), (65, true, 1), (66, true, 2), (67, true, 2), (72, true, 2), (77, true, 2), (79, true, 2), (83, true, 4), (87, true, 1), (89, true, 1), (90, true, 1), (96, true, 2), (97, true, 2), (98, true, 2), (123, false, 1), (124, false, 1), (125, false, 10), (126, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 906), (1, true, 150), (4, true, 390), (6, true, 138), (7, true, 906), (8, true, 936), (9, true, 798), (11, true, 1098), (12, true, 936), (13, true, 990), (14, true, 936), (15, true, 852), (16, true, 1014), (17, true, 54), (18, true, 162), (19, true, 54), (20, true, 162), (21, true, 54), (22, true, 96), (23, true, 66), (24, true, 330), (25, true, 330), (26, true, 330), (27, true, 54), (28, true, 108), (29, true, 54), (30, true, 108), (32, true, 133), (34, true, 54), (35, true, 84), (36, true, 108), (39, true, 330), (40, true, 330), (41, true, 330), (42, true, 138), (44, true, 54), (45, true, 108), (46, true, 54), (47, true, 108), (49, true, 133), (50, true, 54), (51, true, 108), (53, true, 852), (54, true, 719), (55, true, 576), (56, true, 552), (58, true, 576), (59, true, 552), (61, true, 474), (62, true, 24), (63, true, 162), (64, true, 606), (65, true, 522), (66, true, 660), (69, true, 133), (70, true, 54), (71, true, 108), (74, true, 133), (75, true, 54), (76, true, 108), (78, true, 133), (80, true, 133), (85, true, 665), (86, true, 266), (87, true, 54), (88, true, 108), (91, true, 330), (92, true, 64), (93, true, 5), (94, true, 960), (95, true, 960), (96, true, 960), (97, true, 960), (98, true, 798), (99, true, 54), (100, true, 54), (101, true, 108), (102, true, 54), (103, true, 108), (104, true, 54), (105, true, 108), (106, true, 54), (107, true, 108), (108, true, 54), (109, true, 108), (110, true, 54), (111, true, 108), (112, true, 54), (113, true, 108), (114, true, 54), (115, true, 108), (116, true, 54), (117, true, 108), (118, true, 54), (119, true, 54), (120, true, 54), (121, true, 54), (123, false, 84), (124, false, 138), (125, true, 1571)])
    (bcert := [(1252, false, 54), (1253, false, 54), (1254, false, 54), (1256, false, 54), (1260, false, 54), (1262, false, 54), (1268, false, 54), (1284, false, 54), (1288, false, 54), (1316, false, 54), (1320, false, 54), (1348, false, 54), (1352, false, 54), (1380, false, 54), (1381, false, 54), (1382, false, 54), (1384, false, 54), (1388, false, 54), (1390, false, 54), (1396, false, 54), (1412, false, 54), (1416, false, 54), (1444, false, 54), (1448, false, 54), (1476, false, 54), (1480, false, 54), (1508, false, 54), (1509, false, 54), (1510, false, 54), (1512, false, 54), (1516, false, 54), (1518, false, 54), (1524, false, 54), (1540, false, 54), (1544, false, 54), (1572, false, 54), (1576, false, 54), (1604, false, 54), (1608, false, 54)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a6l5edge_R127J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 57 13 1 127 101 2 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a6l5edge_R127J101t2_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (3, true, 1), (5, true, 1), (7, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 1), (31, true, 1), (32, true, 1), (37, true, 11), (43, true, 1), (48, true, 2), (55, true, 1), (56, true, 1), (58, true, 1), (59, true, 1), (64, true, 1), (65, true, 1), (68, true, 2), (73, true, 2), (78, true, 2), (80, true, 1), (82, true, 1), (84, true, 4), (92, true, 1), (94, true, 1), (96, true, 1), (97, true, 1), (98, true, 1), (124, true, 1), (125, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a6l5edge_R127J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

