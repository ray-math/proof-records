import ProofLab.Erdos1011N41S9A5L5R253J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse1)
    (cert := [(0, true, 56), (3, true, 147), (4, true, 85), (5, true, 138), (6, true, 98), (7, true, 9), (8, true, 49), (9, true, 118), (10, true, 40), (11, true, 40), (12, true, 9), (13, true, 9), (14, true, 100), (15, true, 156), (17, true, 9), (18, true, 40), (19, true, 9), (20, true, 18), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 18), (25, true, 9), (26, true, 8), (27, true, 10), (28, true, 9), (29, true, 9), (30, true, 9), (31, true, 18), (32, true, 9), (33, true, 18), (34, true, 9), (35, true, 49), (37, true, 8), (38, true, 1), (39, true, 18), (40, true, 9), (41, true, 18), (42, true, 138), (43, true, 1356), (45, true, 40), (46, true, 116), (47, true, 64), (48, true, 116), (49, true, 40), (50, true, 116), (51, true, 64), (52, true, 116), (54, true, 256), (56, true, 9), (57, true, 256), (59, true, 9), (60, true, 138), (61, true, 118), (62, true, 98), (63, true, 138), (64, true, 20), (65, true, 256), (67, true, 512), (69, true, 49), (71, true, 40), (72, true, 40), (73, true, 40), (75, true, 40), (76, true, 125), (77, true, 46), (78, true, 125), (79, true, 9), (80, true, 80), (81, true, 9), (82, true, 89), (83, true, 9), (84, true, 9), (86, true, 49), (87, true, 9), (88, true, 9), (89, true, 9), (90, true, 9), (91, true, 9), (93, true, 49), (94, true, 9), (95, true, 9), (96, true, 9), (97, true, 9), (98, true, 35), (99, true, 14), (101, true, 32), (102, true, 8), (103, true, 40), (105, true, 9), (106, true, 40), (107, true, 88), (109, true, 156), (110, true, 165), (111, true, 165), (112, true, 165), (113, true, 138), (114, true, 9), (115, true, 9), (116, true, 9), (117, true, 9), (118, true, 9), (119, true, 9), (120, true, 9), (121, true, 9), (122, true, 9), (123, true, 9), (124, true, 9), (125, true, 9), (126, true, 9), (127, true, 9), (128, true, 9), (129, true, 9), (130, true, 9), (131, true, 9), (132, true, 9), (133, true, 9), (134, true, 9), (135, true, 9), (136, true, 9), (137, true, 9), (138, true, 9), (139, true, 9), (140, true, 138), (141, false, 1356)])
    (bcert := [(1126, false, 9), (1134, false, 9), (1142, false, 9), (1158, false, 9), (1190, false, 9), (1222, false, 9), (1254, false, 9), (1262, false, 9), (1270, false, 9), (1380, false, 9), (1381, false, 9), (1382, false, 9), (1384, false, 9), (1388, false, 9), (1390, false, 9), (1396, false, 9), (1398, false, 9), (1412, false, 9), (1414, false, 9), (1416, false, 9), (1444, false, 9), (1446, false, 9), (1448, false, 9), (1476, false, 9), (1478, false, 9), (1480, false, 9), (1508, false, 9), (1510, false, 9), (1516, false, 9), (1518, false, 9), (1524, false, 9), (1526, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse1)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 10), (5, true, 10), (6, true, 10), (10, true, 5), (11, true, 5), (16, true, 10), (18, true, 5), (36, true, 5), (42, true, 10), (44, true, 10), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 6), (51, true, 3), (52, true, 6), (53, true, 45), (55, true, 10), (58, true, 10), (60, true, 10), (63, true, 10), (66, true, 10), (68, true, 20), (69, true, 5), (70, true, 5), (72, true, 5), (74, true, 5), (75, true, 5), (76, true, 6), (77, true, 3), (78, true, 6), (80, true, 10), (81, true, 1), (82, true, 11), (85, true, 5), (92, true, 5), (100, true, 5), (102, true, 5), (104, true, 5), (106, true, 5), (108, true, 5), (109, true, 10), (110, true, 10), (111, true, 10), (113, true, 10), (140, true, 10), (141, true, 10), (142, false, 45)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
