import ProofLab.Erdos1011SparseS9A4L5B1R127J101T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse2)
    (cert := [(23, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (101, false, 1), (102, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l5_R127J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 57 17 0 127 101 2 ++ [⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a4l5_R127J101t2_sparse2)
    (cert := [(0, true, 1120), (1, true, 350), (2, true, 1470), (3, true, 1190), (4, true, 490), (5, true, 1050), (6, true, 140), (7, true, 140), (8, true, 280), (9, true, 140), (10, true, 420), (11, true, 140), (12, true, 505), (13, true, 140), (14, true, 140), (15, true, 70), (16, true, 210), (17, true, 420), (18, true, 322), (19, true, 322), (20, true, 322), (21, true, 505), (22, true, 140), (24, true, 700), (25, true, 1008), (26, true, 1050), (30, true, 40), (31, true, 465), (32, true, 140), (33, true, 505), (34, true, 505), (35, true, 140), (36, true, 322), (37, true, 322), (38, true, 322), (39, true, 1190), (40, true, 1148), (41, true, 378), (42, true, 505), (43, true, 140), (44, true, 505), (45, true, 140), (46, true, 505), (47, true, 505), (48, true, 140), (49, true, 504), (50, true, 868), (51, true, 505), (52, true, 364), (53, true, 1008), (54, true, 140), (55, true, 644), (56, true, 630), (57, true, 742), (58, true, 644), (59, true, 505), (60, true, 465), (61, true, 40), (62, true, 140), (63, true, 40), (64, true, 465), (65, true, 80), (66, true, 40), (67, true, 120), (68, true, 265), (69, true, 140), (70, true, 140), (71, true, 505), (72, true, 302), (73, true, 20), (74, true, 203), (75, true, 965), (76, true, 1610), (77, true, 1470), (78, true, 1470), (79, true, 1470), (80, true, 1050), (81, true, 420), (82, true, 140), (83, true, 140), (84, true, 140), (85, true, 140), (86, true, 140), (87, true, 140), (88, true, 140), (89, true, 140), (90, true, 140), (91, true, 140), (92, true, 140), (93, true, 140), (94, true, 70), (95, true, 140), (96, true, 70), (97, true, 140), (98, true, 70), (99, true, 70), (100, true, 2716), (101, true, 2758)])
    (bcert := [(1252, false, 280), (1253, false, 280), (1254, false, 280), (1256, false, 280), (1257, false, 140), (1260, false, 280), (1262, false, 280), (1268, false, 280), (1270, false, 280), (1272, false, 140), (1284, false, 280), (1285, false, 140), (1286, false, 140), (1288, false, 140), (1289, false, 70), (1300, false, 140), (1304, false, 70), (1316, false, 280), (1317, false, 280), (1318, false, 140), (1320, false, 140), (1321, false, 140), (1348, false, 140), (1349, false, 140), (1352, false, 70), (1380, false, 280), (1381, false, 280), (1382, false, 280), (1384, false, 280), (1385, false, 140), (1388, false, 280), (1390, false, 280), (1396, false, 280), (1398, false, 280), (1400, false, 140), (1412, false, 280), (1413, false, 140), (1414, false, 140), (1416, false, 140), (1417, false, 70), (1428, false, 140), (1432, false, 70), (1444, false, 280), (1445, false, 280), (1446, false, 140), (1448, false, 140), (1449, false, 140), (1476, false, 140), (1477, false, 140), (1480, false, 70), (1508, false, 140), (1509, false, 140), (1510, false, 140), (1512, false, 140), (1516, false, 140), (1518, false, 140), (1524, false, 140), (1526, false, 140), (1540, false, 140), (1572, false, 140), (1573, false, 140)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a4l5_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

