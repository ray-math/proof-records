import ProofLab.Erdos1011N41S9A5L5R255J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse3)
    (cert := [(1, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (17, true, 1), (18, true, 1), (37, true, 1), (45, true, 1), (47, true, 1), (49, true, 1), (50, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (56, true, 13), (58, true, 2), (60, true, 2), (61, true, 2), (63, true, 4), (64, true, 1), (66, true, 1), (67, true, 1), (72, true, 1), (75, true, 1), (80, true, 1), (84, true, 1), (85, true, 1), (88, true, 1), (90, true, 1), (91, true, 1), (95, true, 1), (115, true, 1), (116, true, 1), (117, true, 1), (118, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse3)
    (cert := [(0, true, 1088), (1, true, 698), (2, true, 156), (3, true, 932), (6, true, 33), (7, true, 113), (8, true, 854), (9, true, 776), (10, true, 854), (11, true, 854), (13, true, 156), (14, true, 78), (15, true, 156), (16, true, 78), (19, true, 156), (20, true, 78), (21, true, 156), (22, true, 78), (23, true, 156), (24, true, 156), (25, true, 119), (26, true, 37), (27, true, 78), (28, true, 78), (29, true, 78), (30, true, 156), (31, true, 156), (32, true, 39), (33, true, 117), (34, true, 78), (35, true, 78), (36, true, 78), (38, true, 156), (39, true, 156), (40, true, 156), (41, true, 78), (42, true, 78), (43, true, 78), (44, true, 1010), (45, true, 488), (46, true, 156), (47, true, 488), (48, true, 122), (49, true, 932), (50, true, 1010), (51, true, 444), (52, true, 1010), (55, true, 78), (57, true, 1010), (59, true, 78), (62, true, 854), (65, true, 78), (67, true, 488), (68, true, 122), (69, true, 122), (70, true, 78), (71, true, 122), (72, true, 1010), (73, true, 444), (74, true, 122), (76, true, 78), (77, true, 74), (78, true, 4), (79, true, 78), (81, true, 78), (82, true, 78), (83, true, 78), (86, true, 78), (87, true, 61), (89, true, 366), (90, true, 1088), (91, true, 1088), (92, true, 1088), (93, true, 1088), (94, true, 1088), (95, true, 854), (96, true, 78), (97, true, 78), (98, true, 78), (99, true, 78), (100, true, 78), (101, true, 78), (102, true, 78), (103, true, 78), (104, true, 78), (105, true, 78), (106, true, 78), (107, true, 78), (108, true, 78), (109, true, 78), (110, true, 78), (111, true, 1010), (112, true, 156), (114, true, 444), (115, true, 1010), (116, true, 1332), (117, true, 1332), (118, true, 1010)])
    (bcert := [(1380, false, 78), (1381, false, 78), (1382, false, 78), (1384, false, 78), (1385, false, 78), (1388, false, 78), (1396, false, 78), (1400, false, 78), (1412, false, 78), (1413, false, 78), (1414, false, 78), (1416, false, 78), (1417, false, 78), (1428, false, 78), (1432, false, 78), (1444, false, 78), (1445, false, 78), (1446, false, 78), (1448, false, 78), (1449, false, 78), (1460, false, 78), (1464, false, 78), (1476, false, 78), (1477, false, 78), (1478, false, 78), (1480, false, 78), (1481, false, 78), (1492, false, 78), (1496, false, 78), (1508, false, 78), (1509, false, 78), (1510, false, 78), (1512, false, 78), (1513, false, 78), (1540, false, 78), (1541, false, 78), (1542, false, 78), (1544, false, 78), (1545, false, 78), (1572, false, 78), (1573, false, 78), (1574, false, 78), (1576, false, 78), (1577, false, 78), (1604, false, 78), (1605, false, 78), (1606, false, 78), (1608, false, 78)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
