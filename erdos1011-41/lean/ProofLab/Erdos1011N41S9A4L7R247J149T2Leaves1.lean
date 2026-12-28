import ProofLab.Erdos1011N41S9A4L7R247J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t2_sparse1)
    (cert := [(0, true, 100), (1, true, 6), (3, true, 11), (5, true, 54), (6, true, 92), (8, true, 64), (10, true, 82), (11, true, 108), (12, true, 81), (13, true, 10), (14, true, 81), (15, true, 72), (16, true, 28), (17, true, 18), (18, true, 82), (19, true, 80), (20, true, 64), (21, true, 10), (23, true, 10), (24, true, 10), (25, true, 46), (27, true, 18), (29, true, 46), (31, true, 550), (32, true, 81), (33, true, 243), (35, true, 162), (36, true, 81), (37, true, 11), (38, true, 110), (39, true, 11), (41, true, 18), (43, true, 104), (44, true, 58), (45, true, 119), (46, true, 290), (50, true, 243), (51, true, 162), (52, true, 162), (53, true, 54), (54, true, 118), (55, true, 18), (56, true, 162), (57, true, 8), (58, true, 54), (59, true, 54), (60, true, 54), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 10), (67, true, 81), (70, true, 100), (71, true, 120), (72, true, 12), (73, true, 54), (74, true, 56), (75, true, 18), (76, true, 18), (77, true, 10), (78, true, 18), (79, true, 8), (81, true, 18), (82, true, 18), (83, true, 28), (84, true, 28), (85, true, 28), (86, true, 10), (88, true, 18), (89, true, 18), (91, true, 10), (92, true, 38), (93, false, 550), (94, true, 64), (95, false, 10), (96, false, 290)])
    (bcert := [(172, false, 9), (396, false, 111), (1132, false, 28), (1133, false, 28), (1134, false, 28), (1164, false, 28), (1165, false, 10), (1166, false, 28), (1196, false, 28), (1198, false, 28), (1260, false, 28), (1261, false, 18), (1262, false, 10), (1292, false, 10), (1294, false, 10), (1380, false, 28), (1381, false, 28), (1382, false, 28), (1384, false, 28), (1385, false, 18), (1396, false, 28), (1398, false, 10), (1400, false, 10), (1412, false, 28), (1413, false, 10), (1414, false, 28), (1416, false, 10), (1444, false, 28), (1446, false, 28), (1460, false, 18), (1508, false, 28), (1509, false, 18), (1510, false, 10), (1512, false, 28), (1513, false, 18), (1524, false, 10), (1528, false, 10), (1540, false, 10), (1542, false, 10), (1544, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t2_sparse1)
    (cert := [(0, true, 32), (1, true, 12), (2, true, 8), (3, true, 30), (4, true, 8), (6, true, 24), (7, true, 2), (8, true, 12), (9, true, 22), (10, true, 20), (11, true, 10), (17, true, 8), (18, true, 22), (20, true, 20), (22, true, 12), (23, true, 8), (26, true, 8), (28, true, 4), (30, true, 4), (31, true, 90), (34, true, 22), (35, true, 22), (39, true, 22), (40, true, 4), (42, true, 6), (45, true, 22), (47, true, 24), (48, true, 30), (49, true, 22), (52, true, 22), (54, true, 22), (55, true, 2), (56, true, 22), (58, true, 10), (59, true, 12), (61, true, 2), (62, true, 10), (66, true, 10), (68, true, 11), (69, true, 2), (70, true, 32), (71, true, 40), (72, true, 24), (73, true, 12), (74, true, 22), (76, true, 10), (78, true, 2), (80, true, 2), (81, true, 10), (83, true, 10), (84, true, 10), (85, true, 12), (87, true, 10), (88, true, 8), (90, true, 2), (92, true, 22), (93, false, 90), (94, true, 20), (95, false, 8), (96, true, 54)])
    (bcert := [(1132, false, 12), (1133, false, 12), (1134, false, 12), (1164, false, 12), (1165, false, 2), (1166, false, 12), (1196, false, 12), (1198, false, 12), (1260, false, 12), (1261, false, 12), (1262, false, 10), (1292, false, 2), (1293, false, 2), (1324, false, 2), (1326, false, 2), (1380, false, 10), (1381, false, 10), (1382, false, 10), (1384, false, 10), (1385, false, 10), (1396, false, 10), (1397, false, 2), (1398, false, 8), (1400, false, 2), (1401, false, 2), (1412, false, 10), (1414, false, 10), (1444, false, 10), (1446, false, 10), (1460, false, 8), (1462, false, 8), (1508, false, 10), (1509, false, 10), (1510, false, 8), (1512, false, 10), (1513, false, 10), (1524, false, 2), (1525, false, 2), (1528, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
