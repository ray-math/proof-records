import ProofLab.Erdos1011N41S9A4L7R247J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t2_sparse2)
    (cert := [(0, true, 16), (1, true, 6), (2, true, 10), (3, true, 12), (4, true, 6), (5, true, 12), (7, true, 8), (8, true, 5), (9, true, 10), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 4), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (22, true, 4), (23, true, 2), (24, true, 2), (25, true, 26), (27, true, 3), (31, true, 9), (32, true, 6), (34, true, 3), (36, true, 1), (37, true, 8), (38, true, 5), (40, true, 4), (41, true, 2), (42, true, 11), (43, true, 8), (44, true, 1), (46, true, 6), (47, true, 6), (49, true, 1), (50, true, 5), (52, true, 1), (53, true, 5), (54, true, 1), (56, true, 6), (57, true, 1), (58, true, 5), (61, true, 5), (62, true, 3), (63, true, 12), (64, true, 10), (65, true, 16), (66, true, 12), (67, true, 6), (68, true, 11), (69, true, 5), (70, true, 1), (71, true, 1), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 6), (76, true, 5), (77, true, 4), (78, true, 1), (79, true, 8), (80, false, 26), (82, true, 12)])
    (bcert := [(1132, false, 6), (1133, false, 6), (1134, false, 6), (1164, false, 6), (1165, false, 1), (1166, false, 6), (1196, false, 6), (1198, false, 6), (1260, false, 6), (1261, false, 6), (1262, false, 5), (1292, false, 1), (1293, false, 1), (1324, false, 1), (1326, false, 1), (1380, false, 5), (1381, false, 5), (1382, false, 5), (1384, false, 5), (1385, false, 5), (1396, false, 5), (1397, false, 1), (1398, false, 4), (1400, false, 1), (1401, false, 1), (1412, false, 5), (1414, false, 5), (1444, false, 5), (1446, false, 5), (1460, false, 4), (1462, false, 4), (1508, false, 5), (1509, false, 5), (1510, false, 4), (1512, false, 5), (1513, false, 5), (1524, false, 1), (1525, false, 1), (1528, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t2_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (5, true, 6), (6, true, 4), (7, true, 1), (9, true, 6), (10, true, 4), (11, true, 2), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 2), (16, true, 6), (18, true, 2), (21, true, 2), (23, true, 2), (26, true, 4), (27, true, 3), (28, true, 14), (29, true, 5), (30, true, 3), (31, true, 1), (33, true, 6), (34, true, 3), (35, true, 2), (36, true, 4), (37, true, 3), (39, true, 2), (40, true, 4), (41, true, 2), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 6), (48, true, 6), (49, true, 4), (51, true, 2), (54, true, 4), (55, true, 2), (56, true, 6), (59, true, 2), (60, true, 2), (62, true, 3), (63, true, 6), (64, true, 8), (65, true, 8), (66, true, 6), (67, true, 4), (68, true, 4), (69, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (80, true, 4), (81, false, 14)])
    (bcert := [(1132, false, 2), (1133, false, 2), (1134, false, 2), (1164, false, 2), (1166, false, 2), (1196, false, 2), (1198, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1385, false, 2), (1396, false, 2), (1398, false, 2), (1412, false, 2), (1414, false, 2), (1444, false, 2), (1446, false, 2), (1460, false, 2), (1462, false, 2), (1508, false, 2), (1509, false, 2), (1510, false, 2), (1512, false, 2), (1513, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
