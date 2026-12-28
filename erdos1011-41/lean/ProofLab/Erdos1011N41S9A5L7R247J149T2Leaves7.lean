import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse7)
    (cert := [(0, true, 10), (1, true, 11), (2, true, 14), (3, true, 11), (4, true, 10), (5, true, 3), (6, true, 4), (7, true, 3), (8, true, 3), (9, true, 4), (11, true, 6), (13, true, 4), (15, true, 3), (16, true, 1), (17, true, 4), (18, true, 10), (19, true, 10), (20, true, 2), (21, true, 2), (23, true, 3), (24, true, 6), (25, true, 4), (26, true, 5), (27, true, 6), (28, true, 6), (29, true, 3), (30, true, 14), (31, true, 7), (32, true, 2), (34, true, 9), (36, true, 6), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 6), (43, true, 37), (45, true, 6), (46, true, 2), (47, true, 6), (48, true, 2), (49, true, 6), (50, true, 6), (52, true, 12), (53, true, 3), (54, true, 4), (55, true, 2), (57, true, 1), (59, true, 4), (61, true, 4), (62, true, 3), (63, true, 3), (65, true, 10), (66, true, 10), (67, true, 8), (68, true, 14), (69, true, 6), (70, true, 8), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (80, true, 4), (82, true, 6), (84, true, 6), (85, true, 20), (87, true, 23), (88, false, 37)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1134, false, 4), (1164, false, 4), (1165, false, 4), (1166, false, 4), (1196, false, 4), (1198, false, 4), (1260, false, 4), (1262, false, 4), (1292, false, 4), (1294, false, 4), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1396, false, 4), (1398, false, 4), (1400, false, 4), (1412, false, 4), (1413, false, 4), (1414, false, 4), (1416, false, 4), (1444, false, 4), (1446, false, 4), (1508, false, 4), (1510, false, 4), (1512, false, 4), (1524, false, 4), (1526, false, 4), (1528, false, 4), (1540, false, 4), (1542, false, 4), (1544, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse7)
    (cert := [(0, true, 21), (1, true, 17), (2, true, 8), (3, true, 17), (4, true, 21), (5, true, 4), (7, true, 4), (8, true, 4), (10, true, 4), (12, true, 1), (13, true, 8), (14, true, 1), (15, true, 8), (17, true, 4), (18, true, 8), (19, true, 17), (20, true, 4), (22, true, 8), (23, true, 4), (24, true, 8), (26, true, 12), (29, true, 4), (30, true, 19), (31, true, 17), (33, true, 1), (34, true, 11), (35, true, 2), (37, true, 6), (38, true, 8), (39, true, 4), (40, true, 8), (42, true, 8), (44, true, 8), (46, true, 8), (47, true, 1), (51, true, 8), (55, true, 6), (56, true, 3), (58, true, 4), (60, true, 4), (64, true, 4), (65, true, 8), (66, true, 12), (67, true, 12), (68, true, 17), (69, true, 8), (70, true, 22), (71, true, 9), (72, true, 9), (73, true, 4), (74, true, 4), (75, true, 13), (76, true, 9), (78, true, 4), (79, true, 9), (81, true, 8), (82, true, 8), (85, true, 25), (86, true, 4), (87, true, 36), (88, true, 8), (89, false, 9)])
    (bcert := [(1132, false, 9), (1133, false, 9), (1134, false, 9), (1164, false, 9), (1165, false, 9), (1166, false, 9), (1196, false, 9), (1198, false, 9), (1260, false, 9), (1262, false, 9), (1292, false, 9), (1294, false, 9), (1324, false, 5), (1326, false, 5), (1380, false, 13), (1381, false, 13), (1382, false, 13), (1384, false, 13), (1385, false, 13), (1396, false, 13), (1398, false, 13), (1412, false, 13), (1413, false, 13), (1414, false, 13), (1416, false, 13), (1417, false, 13), (1444, false, 13), (1446, false, 13), (1460, false, 13), (1462, false, 13), (1508, false, 13), (1509, false, 4), (1510, false, 13), (1512, false, 4), (1513, false, 4), (1524, false, 9), (1526, false, 9), (1540, false, 13), (1541, false, 4), (1542, false, 13), (1544, false, 4), (1545, false, 4), (1572, false, 9), (1574, false, 9), (1588, false, 9), (1590, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
