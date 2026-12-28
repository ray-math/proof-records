import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse8)
    (cert := [(0, true, 170), (1, true, 158), (2, true, 158), (3, true, 4), (4, true, 158), (5, true, 158), (6, true, 158), (7, true, 170), (8, true, 170), (9, true, 170), (10, true, 170), (11, true, 170), (12, true, 170), (13, true, 4), (14, true, 4), (15, true, 12), (20, true, 12), (24, true, 12), (28, true, 12), (33, true, 12), (38, true, 158), (39, true, 158), (43, true, 12), (48, true, 12), (49, true, 170), (50, true, 170), (51, true, 158), (52, true, 158), (54, true, 158), (57, true, 162), (60, true, 160), (61, true, 154), (62, true, 8), (63, true, 12), (64, true, 12), (65, true, 12), (66, true, 12), (67, true, 12), (68, true, 12), (69, true, 158), (70, true, 14), (73, true, 2), (74, true, 2), (75, true, 77), (78, true, 158), (79, true, 158), (80, true, 158), (82, true, 158), (83, true, 12), (90, true, 158), (92, true, 352), (93, false, 12), (95, false, 12), (96, true, 316)])
    (bcert := [(102, false, 2), (108, false, 2), (116, false, 2), (358, false, 2), (364, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse8)
    (cert := [(0, true, 70), (3, true, 40), (5, true, 70), (7, true, 102), (8, true, 102), (9, true, 86), (10, true, 102), (11, true, 86), (12, true, 86), (13, true, 8), (14, true, 8), (16, true, 16), (17, true, 4), (18, true, 12), (19, true, 16), (21, true, 16), (22, true, 16), (23, true, 16), (25, true, 16), (26, true, 16), (27, true, 16), (29, true, 16), (30, true, 8), (31, true, 8), (32, true, 16), (34, true, 16), (35, true, 2), (36, true, 14), (37, true, 16), (40, true, 6), (41, true, 10), (42, true, 16), (44, true, 16), (45, true, 10), (46, true, 6), (47, true, 16), (48, true, 70), (49, true, 70), (50, true, 70), (52, true, 58), (53, true, 12), (54, true, 58), (55, true, 70), (56, true, 66), (57, true, 38), (58, true, 12), (59, true, 12), (60, true, 58), (61, true, 62), (69, true, 54), (71, true, 4), (72, true, 4), (74, true, 4), (75, true, 23), (76, true, 70), (77, true, 70), (78, true, 70), (79, true, 70), (80, true, 70), (81, true, 70), (82, true, 54), (84, true, 16), (85, true, 12), (86, true, 4), (87, true, 16), (88, true, 12), (89, true, 4), (91, true, 12), (92, true, 210), (93, false, 16), (95, true, 136)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (1380, false, 16), (1381, false, 16), (1382, false, 16), (1384, false, 16), (1385, false, 12), (1388, false, 16), (1389, false, 12), (1396, false, 16), (1398, false, 4), (1400, false, 4), (1412, false, 16), (1413, false, 4), (1414, false, 16), (1420, false, 16), (1428, false, 12), (1444, false, 16), (1445, false, 4), (1446, false, 16), (1452, false, 16), (1460, false, 12), (1476, false, 16), (1477, false, 4), (1478, false, 16), (1484, false, 16), (1492, false, 12), (1508, false, 16), (1509, false, 4), (1510, false, 16), (1516, false, 16), (1524, false, 12), (1540, false, 16), (1541, false, 4), (1542, false, 16), (1548, false, 16), (1556, false, 12), (1572, false, 16), (1573, false, 4), (1574, false, 16), (1580, false, 16), (1588, false, 12), (1604, false, 16), (1605, false, 4), (1606, false, 16), (1612, false, 16), (1620, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
