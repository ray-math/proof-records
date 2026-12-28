import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(392, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(392, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse2)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 6), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (21, true, 3), (29, true, 2), (30, true, 1), (31, true, 8), (33, true, 1), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 4), (42, true, 3), (45, true, 2), (46, true, 1), (47, true, 4), (50, true, 3), (52, true, 2), (53, true, 2), (57, true, 2), (63, true, 1), (65, true, 2), (66, true, 1), (67, true, 2), (68, true, 2), (88, true, 2), (89, true, 8), (90, false, 3), (91, true, 2), (92, true, 2), (93, false, 4), (94, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(392, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], some (1 : Int), none⟩, ⟨[(392, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse2)
    (cert := [(0, true, 24), (2, true, 8), (4, true, 17), (5, true, 8), (7, true, 18), (10, true, 15), (11, true, 4), (12, true, 14), (13, true, 11), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 2), (18, true, 6), (19, true, 3), (20, true, 5), (21, true, 67), (22, true, 8), (23, true, 3), (24, true, 6), (25, true, 6), (26, true, 3), (27, true, 11), (28, true, 3), (29, true, 4), (30, true, 4), (32, true, 1), (33, true, 10), (34, true, 2), (35, true, 12), (36, true, 4), (38, true, 8), (39, true, 12), (40, true, 16), (41, true, 12), (43, true, 3), (44, true, 8), (46, true, 4), (48, true, 5), (49, true, 3), (50, true, 4), (51, true, 8), (53, true, 15), (54, true, 1), (55, true, 1), (56, true, 8), (58, true, 3), (59, true, 3), (60, true, 9), (61, true, 9), (62, true, 2), (63, true, 4), (64, true, 18), (65, true, 21), (66, true, 21), (67, true, 15), (68, true, 8), (69, true, 15), (70, true, 6), (71, true, 6), (72, true, 1), (73, true, 3), (74, true, 1), (75, true, 1), (76, true, 3), (77, true, 3), (78, true, 9), (79, true, 9), (80, true, 2), (81, true, 10), (82, true, 3), (83, true, 2), (84, true, 2), (85, true, 3), (86, true, 6), (87, true, 3), (88, true, 4), (90, false, 67), (91, true, 12), (92, true, 15), (94, true, 36)])
    (bcert := [(1132, false, 5), (1133, false, 5), (1134, false, 5), (1164, false, 5), (1166, false, 5), (1196, false, 5), (1198, false, 5), (1260, false, 5), (1261, false, 2), (1262, false, 2), (1292, false, 3), (1380, false, 12), (1381, false, 12), (1382, false, 12), (1384, false, 12), (1385, false, 12), (1388, false, 2), (1390, false, 2), (1396, false, 12), (1397, false, 6), (1398, false, 6), (1400, false, 6), (1401, false, 6), (1412, false, 12), (1413, false, 12), (1414, false, 10), (1416, false, 12), (1417, false, 12), (1444, false, 12), (1446, false, 10), (1460, false, 6), (1462, false, 4), (1508, false, 12), (1509, false, 12), (1510, false, 9), (1512, false, 12), (1513, false, 12), (1516, false, 2), (1524, false, 6), (1525, false, 6), (1528, false, 6), (1529, false, 6), (1540, false, 12), (1541, false, 12), (1542, false, 7), (1544, false, 12), (1545, false, 12), (1572, false, 3), (1574, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
