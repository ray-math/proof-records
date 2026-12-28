import ProofLab.Erdos1011N41S9A4L7R247J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t2_sparse0)
    (cert := [(0, true, 660), (1, true, 108), (3, true, 452), (4, true, 100), (7, true, 511), (8, true, 208), (9, true, 452), (10, true, 100), (11, true, 457), (12, true, 308), (13, true, 452), (14, true, 40), (15, true, 208), (16, true, 208), (17, true, 68), (18, true, 208), (19, true, 68), (20, true, 203), (23, true, 49), (25, true, 308), (27, true, 100), (30, true, 100), (32, true, 100), (35, true, 252), (36, true, 54), (37, true, 54), (38, true, 105), (39, true, 140), (40, true, 7), (42, true, 208), (43, true, 452), (44, true, 104), (46, true, 308), (47, true, 208), (48, true, 68), (49, true, 556), (52, true, 416), (53, true, 2462), (55, true, 68), (56, true, 203), (59, true, 556), (61, true, 416), (62, true, 54), (63, true, 54), (64, true, 203), (66, true, 308), (67, true, 308), (69, true, 100), (71, true, 308), (72, true, 308), (78, true, 103), (79, true, 103), (80, true, 203), (81, true, 252), (82, true, 103), (83, true, 34), (84, true, 134), (85, true, 6), (86, true, 511), (87, true, 560), (88, true, 252), (89, true, 611), (90, true, 308), (91, true, 54), (92, true, 347), (96, true, 149), (97, true, 149), (98, true, 100), (103, true, 49), (104, true, 49), (105, true, 149), (106, true, 198), (107, true, 49), (108, true, 149), (109, true, 198), (110, true, 149), (112, true, 49), (113, true, 100), (115, false, 2670)])
    (bcert := [(1132, false, 198), (1133, false, 198), (1134, false, 198), (1164, false, 198), (1165, false, 198), (1166, false, 198), (1196, false, 198), (1198, false, 198), (1260, false, 198), (1261, false, 98), (1262, false, 198), (1292, false, 198), (1293, false, 98), (1294, false, 198), (1380, false, 149), (1381, false, 149), (1382, false, 149), (1384, false, 149), (1385, false, 149), (1396, false, 149), (1398, false, 149), (1412, false, 149), (1413, false, 149), (1414, false, 149), (1416, false, 149), (1417, false, 149), (1444, false, 149), (1446, false, 149), (1508, false, 149), (1509, false, 49), (1510, false, 149), (1512, false, 49), (1513, false, 49), (1524, false, 100), (1526, false, 100), (1540, false, 149), (1541, false, 49), (1542, false, 149), (1544, false, 49)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t2_sparse0)
    (cert := [(0, true, 57), (1, true, 12), (2, true, 74), (3, true, 74), (5, true, 11), (6, true, 10), (7, true, 37), (8, true, 12), (9, true, 50), (11, true, 68), (12, true, 68), (14, true, 24), (15, true, 18), (16, true, 18), (18, true, 18), (20, true, 1), (21, true, 12), (22, true, 11), (24, true, 36), (26, true, 356), (28, true, 56), (29, true, 24), (31, true, 56), (33, true, 56), (34, true, 48), (35, true, 1), (40, true, 1), (41, true, 312), (42, true, 18), (44, true, 54), (45, true, 36), (47, true, 18), (49, true, 4), (50, true, 50), (51, true, 25), (52, true, 36), (54, true, 37), (57, true, 19), (58, true, 35), (60, true, 36), (65, true, 36), (68, true, 92), (70, true, 1), (71, true, 36), (72, true, 12), (73, true, 12), (74, true, 12), (75, true, 25), (76, true, 25), (77, true, 25), (84, true, 18), (86, true, 37), (87, true, 37), (88, true, 37), (89, true, 93), (90, true, 12), (92, true, 89), (93, true, 23), (94, true, 48), (95, true, 25), (98, true, 56), (99, true, 1), (100, true, 25), (101, true, 25), (102, true, 25), (108, true, 56), (109, true, 33), (111, true, 24), (113, true, 56), (114, true, 1), (115, true, 19), (116, false, 312), (117, false, 356)])
    (bcert := [(1132, false, 33), (1133, false, 33), (1134, false, 33), (1164, false, 33), (1165, false, 8), (1166, false, 33), (1196, false, 33), (1198, false, 33), (1260, false, 33), (1262, false, 32), (1292, false, 8), (1294, false, 8), (1324, false, 33), (1326, false, 32), (1380, false, 56), (1381, false, 56), (1382, false, 56), (1384, false, 56), (1385, false, 56), (1396, false, 56), (1398, false, 55), (1412, false, 56), (1413, false, 31), (1414, false, 56), (1416, false, 31), (1417, false, 31), (1444, false, 56), (1446, false, 56), (1460, false, 56), (1462, false, 55), (1508, false, 56), (1510, false, 55), (1524, false, 56), (1526, false, 55), (1540, false, 31), (1542, false, 31), (1572, false, 56), (1574, false, 55), (1588, false, 56)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
