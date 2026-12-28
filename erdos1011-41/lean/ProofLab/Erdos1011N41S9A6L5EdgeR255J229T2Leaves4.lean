import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse4)
    (cert := [(0, true, 46), (1, true, 46), (2, true, 42), (3, true, 50), (4, true, 50), (5, true, 46), (6, true, 50), (7, true, 46), (8, true, 46), (9, true, 46), (10, true, 46), (11, true, 4), (12, true, 4), (14, true, 4), (16, true, 4), (18, true, 4), (19, true, 4), (21, true, 4), (24, true, 4), (25, true, 4), (27, true, 2), (29, true, 2), (30, true, 42), (31, true, 42), (32, true, 4), (38, true, 4), (40, true, 4), (41, true, 4), (44, true, 46), (45, true, 46), (46, true, 2), (47, true, 44), (48, true, 44), (49, true, 2), (50, true, 2), (52, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (69, true, 2), (70, true, 42), (71, true, 42), (72, true, 16), (73, true, 28), (76, true, 22), (78, true, 22), (80, true, 14), (81, true, 28), (82, true, 21), (83, true, 50), (84, true, 50), (85, true, 50), (86, true, 46), (87, true, 46), (88, true, 46), (89, true, 42), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 46), (110, true, 2), (113, true, 84)])
    (bcert := [(102, false, 42), (108, false, 42), (110, false, 38), (116, false, 42), (118, false, 38), (358, false, 38), (364, false, 40), (366, false, 126), (372, false, 40), (374, false, 126), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1396, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1444, false, 2), (1445, false, 2), (1446, false, 2), (1476, false, 2), (1477, false, 2), (1478, false, 2), (1508, false, 2), (1509, false, 2), (1510, false, 2), (1540, false, 2), (1541, false, 2), (1542, false, 2), (1572, false, 2), (1573, false, 2), (1574, false, 2), (1604, false, 2), (1605, false, 2), (1606, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse4)
    (cert := [(0, true, 158), (1, true, 770), (2, true, 126), (3, true, 802), (4, true, 802), (5, true, 158), (6, true, 802), (7, true, 158), (8, true, 158), (9, true, 182), (10, true, 158), (11, true, 32), (13, true, 56), (15, true, 32), (16, true, 56), (17, true, 32), (20, true, 56), (22, true, 32), (23, true, 56), (26, true, 32), (28, true, 56), (33, true, 32), (34, true, 714), (35, true, 714), (36, true, 42), (37, true, 14), (39, true, 32), (42, true, 56), (43, true, 588), (44, true, 158), (45, true, 182), (46, true, 4), (47, true, 154), (48, true, 154), (49, true, 4), (51, true, 28), (53, true, 4), (54, true, 28), (56, true, 4), (57, true, 28), (60, true, 4), (61, true, 28), (63, true, 4), (64, true, 28), (67, true, 4), (68, true, 28), (70, true, 126), (71, true, 126), (72, true, 18), (74, true, 90), (75, true, 22), (77, true, 154), (79, true, 126), (82, true, 63), (83, true, 214), (84, true, 214), (85, true, 214), (86, true, 746), (87, true, 746), (88, true, 746), (89, true, 126), (90, true, 28), (91, true, 4), (92, true, 28), (93, true, 4), (94, true, 28), (95, true, 4), (96, true, 28), (97, true, 4), (98, true, 28), (99, true, 4), (100, true, 28), (101, true, 4), (102, true, 28), (103, true, 4), (104, true, 28), (105, true, 4), (106, true, 28), (107, true, 28), (108, true, 28), (109, true, 158), (110, true, 4), (111, false, 588), (112, true, 1428)])
    (bcert := [(102, false, 126), (108, false, 126), (110, false, 70), (116, false, 126), (118, false, 94), (358, false, 70), (364, false, 98), (366, false, 378), (372, false, 98), (374, false, 378), (1380, false, 28), (1381, false, 28), (1382, false, 28), (1384, false, 28), (1388, false, 28), (1390, false, 24), (1396, false, 28), (1400, false, 28), (1412, false, 28), (1413, false, 28), (1414, false, 28), (1444, false, 28), (1445, false, 28), (1446, false, 28), (1476, false, 28), (1477, false, 28), (1478, false, 28), (1508, false, 28), (1509, false, 28), (1510, false, 28), (1540, false, 28), (1541, false, 28), (1542, false, 28), (1572, false, 28), (1573, false, 28), (1574, false, 28), (1604, false, 28), (1605, false, 28), (1606, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
