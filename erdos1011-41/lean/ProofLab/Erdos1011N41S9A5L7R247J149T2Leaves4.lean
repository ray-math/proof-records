import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse4)
    (cert := [(0, true, 9), (1, true, 1), (3, true, 5), (5, true, 2), (7, true, 1), (9, true, 6), (10, true, 5), (12, true, 8), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 1), (19, true, 1), (21, true, 6), (22, true, 1), (24, true, 1), (25, true, 1), (27, true, 1), (28, true, 7), (29, true, 2), (32, true, 1), (33, true, 2), (34, true, 6), (35, true, 3), (36, true, 6), (38, true, 5), (39, true, 4), (40, true, 27), (41, true, 6), (42, true, 3), (43, true, 4), (44, true, 5), (45, true, 1), (47, true, 6), (49, true, 3), (50, true, 4), (51, true, 1), (52, true, 4), (53, true, 6), (56, true, 6), (58, true, 2), (59, true, 5), (60, true, 1), (61, true, 6), (63, true, 6), (65, true, 12), (67, true, 1), (68, true, 2), (70, true, 1), (71, true, 3), (72, true, 2), (74, true, 1), (75, true, 1), (76, true, 2), (77, true, 3), (79, true, 3), (81, true, 7), (82, true, 8), (83, true, 8), (84, true, 8), (85, true, 6), (86, true, 3), (87, true, 1), (89, true, 1), (91, true, 1), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 2), (97, true, 1), (98, true, 1), (99, true, 2), (100, true, 2), (101, true, 1), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 6), (108, true, 6), (109, true, 7), (110, false, 27)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1260, false, 1), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1385, false, 2), (1396, false, 2), (1398, false, 1), (1412, false, 2), (1413, false, 1), (1414, false, 2), (1416, false, 1), (1417, false, 1), (1444, false, 2), (1446, false, 2), (1460, false, 2), (1462, false, 1), (1508, false, 2), (1509, false, 1), (1510, false, 1), (1512, false, 1), (1513, false, 1), (1524, false, 1), (1540, false, 1), (1542, false, 1), (1572, false, 1), (1588, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse4)
    (cert := [(0, true, 10), (1, true, 20), (2, true, 22), (3, true, 69), (4, true, 62), (5, true, 48), (6, true, 36), (7, true, 64), (8, true, 61), (9, true, 60), (10, true, 67), (11, true, 38), (12, true, 66), (13, true, 56), (14, true, 2), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 4), (20, true, 60), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 129), (29, true, 6), (30, true, 123), (31, true, 4), (32, true, 4), (33, true, 6), (34, true, 60), (35, true, 1), (36, true, 60), (37, true, 2), (38, true, 31), (39, true, 30), (41, true, 60), (42, true, 1), (44, true, 61), (46, true, 4), (48, true, 2), (49, true, 1), (52, true, 61), (54, true, 2), (55, true, 317), (56, true, 60), (57, true, 2), (58, true, 58), (59, true, 6), (60, true, 2), (62, true, 60), (64, true, 60), (66, true, 120), (67, true, 1), (69, true, 4), (72, true, 7), (73, true, 4), (75, true, 6), (76, true, 6), (78, true, 1), (79, true, 1), (80, true, 29), (81, true, 64), (82, true, 68), (83, true, 191), (84, true, 66), (85, true, 38), (86, true, 8), (87, true, 2), (88, true, 4), (89, true, 4), (90, true, 2), (91, true, 4), (92, true, 2), (93, true, 4), (94, true, 2), (95, true, 4), (96, true, 6), (97, true, 4), (98, true, 6), (99, true, 6), (100, true, 6), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 4), (105, true, 2), (107, true, 60), (108, true, 60), (109, true, 129), (111, false, 123), (112, false, 317)])
    (bcert := [(1132, false, 2), (1133, false, 2), (1134, false, 2), (1164, false, 2), (1166, false, 2), (1196, false, 2), (1198, false, 2), (1260, false, 2), (1262, false, 2), (1380, false, 6), (1381, false, 6), (1382, false, 6), (1384, false, 6), (1385, false, 6), (1396, false, 6), (1398, false, 4), (1412, false, 6), (1413, false, 2), (1414, false, 6), (1416, false, 2), (1417, false, 2), (1444, false, 6), (1446, false, 6), (1460, false, 6), (1462, false, 4), (1508, false, 6), (1509, false, 4), (1510, false, 4), (1512, false, 4), (1513, false, 4), (1524, false, 2), (1540, false, 2), (1542, false, 2), (1572, false, 2), (1588, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
