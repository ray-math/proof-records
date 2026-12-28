import ProofLab.Erdos1011N41S9A4L5R255J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R255J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R255J101t2_sparse0)
    (cert := [(0, true, 432), (2, true, 422), (6, true, 428), (7, true, 328), (8, true, 220), (9, true, 144), (10, true, 100), (11, true, 208), (12, true, 18), (13, true, 100), (14, true, 104), (16, true, 100), (17, true, 104), (18, true, 336), (20, true, 92), (21, true, 8), (22, true, 52), (23, true, 52), (25, true, 100), (27, true, 1644), (31, true, 104), (33, true, 100), (35, true, 100), (39, true, 72), (40, true, 28), (42, true, 104), (44, true, 104), (47, true, 104), (48, true, 100), (51, true, 100), (55, true, 100), (57, true, 104), (59, true, 104), (61, true, 104), (63, true, 100), (67, true, 104), (70, true, 346), (71, true, 346), (72, true, 110), (73, true, 118), (74, true, 118), (75, true, 346), (76, true, 328), (77, true, 18), (78, true, 24), (80, true, 312), (81, true, 68), (82, true, 68), (83, true, 328), (84, true, 8), (85, true, 68), (86, true, 68), (87, true, 336), (88, true, 16), (89, true, 320), (90, true, 346), (91, true, 346), (92, true, 40), (93, true, 28), (94, true, 346), (95, true, 186), (96, true, 42), (97, true, 118), (98, true, 346), (102, true, 346), (103, true, 68), (104, true, 68), (105, true, 68), (106, true, 48), (107, true, 20), (108, true, 68), (109, true, 163), (110, true, 10), (111, true, 432), (112, true, 432), (113, true, 196), (114, true, 532), (115, true, 532), (116, true, 328), (117, true, 68), (118, true, 68), (119, true, 68), (120, true, 68), (121, true, 68), (122, true, 68), (123, true, 68), (124, true, 68), (125, true, 68), (126, true, 68), (127, true, 68), (128, true, 68), (129, true, 36), (131, true, 32), (132, true, 68), (133, false, 1644)])
    (bcert := [(1380, false, 68), (1381, false, 68), (1382, false, 68), (1384, false, 68), (1388, false, 68), (1389, false, 32), (1390, false, 68), (1396, false, 68), (1398, false, 36), (1412, false, 68), (1416, false, 68), (1444, false, 68), (1448, false, 68), (1476, false, 68), (1480, false, 68), (1508, false, 68), (1509, false, 32), (1510, false, 68), (1516, false, 68), (1517, false, 32), (1518, false, 68), (1524, false, 36), (1526, false, 36)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R255J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R255J101t2_sparse0)
    (cert := [(0, true, 64), (1, true, 6), (2, true, 49), (3, true, 36), (4, true, 7), (5, true, 7), (6, true, 57), (7, true, 50), (8, true, 50), (13, true, 7), (14, true, 14), (15, true, 7), (17, true, 14), (19, true, 50), (20, true, 7), (22, true, 13), (23, true, 1), (24, true, 7), (26, true, 7), (28, true, 99), (29, true, 64), (30, true, 7), (32, true, 3), (33, true, 4), (34, true, 7), (36, true, 7), (37, true, 7), (38, true, 14), (41, true, 7), (43, true, 7), (44, true, 2), (45, true, 12), (46, true, 7), (48, true, 7), (49, true, 7), (50, true, 7), (52, true, 7), (53, true, 1), (54, true, 13), (56, true, 7), (58, true, 7), (60, true, 14), (62, true, 7), (64, true, 7), (65, true, 7), (66, true, 7), (68, true, 6), (69, true, 1), (70, true, 50), (71, true, 50), (72, true, 22), (73, true, 14), (74, true, 14), (75, true, 50), (76, true, 50), (79, true, 50), (81, true, 7), (82, true, 7), (84, true, 50), (85, true, 7), (86, true, 7), (87, true, 50), (88, true, 50), (90, true, 50), (91, true, 50), (94, true, 50), (95, true, 36), (96, true, 14), (98, true, 22), (99, true, 7), (100, true, 21), (101, true, 50), (109, true, 25), (111, true, 64), (112, true, 64), (113, true, 71), (114, true, 71), (115, true, 21), (116, true, 50), (117, true, 7), (118, true, 7), (119, true, 7), (120, true, 7), (121, true, 7), (128, true, 7), (130, true, 7), (132, true, 7), (133, true, 99), (134, false, 64)])
    (bcert := [(1380, false, 7), (1381, false, 7), (1382, false, 7), (1384, false, 7), (1388, false, 7), (1390, false, 7), (1396, false, 7), (1398, false, 7), (1412, false, 7), (1416, false, 7), (1444, false, 7), (1448, false, 7), (1476, false, 7), (1480, false, 7), (1508, false, 7), (1509, false, 7), (1510, false, 7), (1512, false, 7), (1516, false, 7), (1518, false, 7), (1524, false, 7), (1526, false, 7), (1540, false, 7), (1544, false, 7), (1572, false, 7), (1576, false, 7), (1604, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
