import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse8)
    (cert := [(0, true, 87), (2, true, 11), (4, true, 22), (5, true, 72), (6, true, 15), (7, true, 57), (8, true, 46), (9, true, 72), (10, true, 57), (11, true, 57), (12, true, 15), (15, true, 72), (17, true, 19), (18, true, 11), (19, true, 19), (20, true, 19), (21, true, 4), (22, true, 11), (25, true, 11), (26, true, 19), (27, true, 12), (28, true, 5), (29, true, 2), (30, true, 4), (31, true, 11), (35, true, 11), (36, true, 5), (37, true, 14), (38, true, 11), (40, true, 57), (41, true, 246), (45, true, 72), (48, true, 72), (52, true, 72), (55, true, 15), (56, true, 15), (57, true, 72), (59, true, 15), (60, true, 15), (61, true, 34), (62, true, 38), (63, true, 38), (64, true, 23), (65, true, 11), (66, true, 72), (69, true, 72), (72, true, 4), (74, true, 76), (75, true, 72), (76, true, 83), (80, true, 4), (81, true, 4), (84, true, 4), (85, true, 4), (88, true, 36), (89, true, 87), (90, true, 15), (91, true, 87), (92, true, 87), (93, true, 87), (94, true, 57), (95, true, 30), (96, true, 4), (98, true, 4), (100, true, 15), (101, true, 15), (102, true, 15), (103, true, 15), (104, true, 4), (106, true, 4), (107, true, 4), (109, true, 4), (110, true, 4), (112, true, 15), (113, true, 15), (114, true, 11), (115, true, 4), (116, true, 15), (118, true, 57), (119, false, 246), (120, true, 231)])
    (bcert := [(1126, false, 15), (1134, false, 15), (1142, false, 15), (1158, false, 15), (1190, false, 15), (1222, false, 15), (1254, false, 15), (1262, false, 15), (1270, false, 15), (1286, false, 11), (1318, false, 11), (1350, false, 11), (1380, false, 15), (1381, false, 15), (1384, false, 15), (1385, false, 15), (1388, false, 15), (1396, false, 15), (1412, false, 15), (1413, false, 15), (1416, false, 15), (1417, false, 15), (1444, false, 15), (1445, false, 15), (1448, false, 15), (1449, false, 15), (1476, false, 15), (1477, false, 15), (1480, false, 15), (1508, false, 15), (1509, false, 11), (1512, false, 11), (1513, false, 11), (1516, false, 15), (1524, false, 15), (1540, false, 11), (1541, false, 11), (1544, false, 11), (1572, false, 11), (1573, false, 11), (1576, false, 11), (1604, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse8)
    (cert := [(0, true, 62), (1, true, 11), (2, true, 30), (3, true, 19), (4, true, 16), (7, true, 46), (10, true, 46), (11, true, 46), (13, true, 23), (14, true, 23), (15, true, 46), (16, true, 23), (18, true, 16), (22, true, 16), (23, true, 8), (24, true, 16), (31, true, 16), (32, true, 6), (33, true, 2), (34, true, 6), (35, true, 10), (38, true, 14), (39, true, 2), (40, true, 46), (42, true, 46), (43, true, 23), (44, true, 20), (45, true, 18), (46, true, 31), (47, true, 23), (48, true, 31), (49, true, 7), (50, true, 31), (51, true, 92), (53, true, 46), (54, true, 8), (56, true, 8), (58, true, 46), (59, true, 8), (60, true, 8), (61, true, 46), (63, true, 22), (64, true, 24), (67, true, 46), (68, true, 23), (69, true, 1), (70, true, 37), (71, true, 31), (73, true, 46), (77, true, 46), (78, true, 8), (79, true, 8), (82, true, 8), (83, true, 8), (86, true, 8), (87, true, 23), (89, true, 62), (90, true, 16), (91, true, 62), (92, true, 62), (93, true, 62), (94, true, 27), (95, true, 16), (97, true, 8), (99, true, 8), (100, true, 8), (101, true, 8), (102, true, 8), (103, true, 8), (105, true, 8), (106, true, 8), (108, true, 8), (109, true, 8), (111, true, 8), (112, true, 8), (113, true, 8), (114, true, 8), (117, true, 8), (118, true, 46), (119, true, 46), (120, false, 92)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1190, false, 8), (1222, false, 8), (1254, false, 8), (1262, false, 8), (1270, false, 8), (1380, false, 8), (1381, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1396, false, 8), (1412, false, 8), (1413, false, 8), (1416, false, 8), (1417, false, 8), (1444, false, 8), (1445, false, 8), (1448, false, 8), (1449, false, 8), (1476, false, 8), (1477, false, 8), (1480, false, 8), (1508, false, 8), (1516, false, 8), (1524, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
