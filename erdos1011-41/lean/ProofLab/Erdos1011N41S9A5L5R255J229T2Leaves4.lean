import ProofLab.Erdos1011N41S9A5L5R255J229T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse4)
    (cert := [(0, true, 336), (1, true, 16), (2, true, 316), (3, true, 250), (6, true, 300), (7, true, 300), (9, true, 86), (10, true, 66), (11, true, 86), (12, true, 58), (13, true, 8), (16, true, 86), (17, true, 66), (18, true, 86), (20, true, 66), (22, true, 86), (23, true, 66), (24, true, 250), (25, true, 250), (26, true, 86), (27, true, 66), (28, true, 200), (29, true, 100), (31, true, 86), (32, true, 18), (34, true, 22), (35, true, 26), (37, true, 392), (38, true, 400), (40, true, 550), (41, true, 326), (42, true, 36), (43, true, 874), (44, true, 624), (46, true, 10), (47, true, 10), (48, true, 200), (49, true, 50), (51, true, 50), (52, true, 10), (54, true, 100), (55, true, 10), (56, true, 50), (57, true, 150), (59, true, 100), (60, true, 10), (62, true, 100), (64, true, 200), (65, true, 100), (66, true, 10), (67, true, 16), (68, true, 84), (71, true, 200), (72, true, 100), (74, true, 100), (75, true, 50), (76, true, 50), (77, true, 100), (80, true, 100), (81, true, 25), (82, true, 100), (83, true, 402), (84, true, 402), (85, true, 202), (86, true, 336), (87, true, 336), (88, true, 336), (89, true, 402), (90, true, 402), (91, true, 402), (92, true, 250), (93, true, 76), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 76), (101, true, 10), (102, true, 66), (103, true, 874), (104, false, 100), (105, false, 624), (106, true, 500)])
    (bcert := [(102, false, 150), (108, false, 150), (116, false, 150), (358, false, 8), (372, false, 74), (374, false, 514), (1380, false, 76), (1381, false, 76), (1382, false, 76), (1384, false, 76), (1385, false, 10), (1388, false, 76), (1390, false, 76), (1396, false, 76), (1398, false, 76), (1400, false, 66), (1412, false, 76), (1413, false, 76), (1414, false, 66), (1416, false, 10), (1417, false, 10), (1444, false, 76), (1445, false, 76), (1446, false, 66), (1448, false, 10), (1449, false, 10), (1476, false, 76), (1477, false, 76), (1478, false, 66), (1480, false, 10), (1481, false, 10), (1508, false, 76), (1509, false, 76), (1510, false, 66), (1512, false, 10), (1513, false, 10), (1540, false, 76), (1541, false, 76), (1542, false, 66), (1544, false, 10), (1545, false, 10), (1572, false, 76), (1573, false, 76), (1574, false, 66), (1576, false, 10), (1577, false, 10), (1604, false, 76), (1605, false, 76), (1606, false, 66), (1608, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse4)
    (cert := [(0, true, 33), (2, true, 33), (4, true, 28), (5, true, 28), (6, true, 28), (7, true, 28), (8, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (14, true, 2), (15, true, 3), (17, true, 5), (18, true, 5), (19, true, 5), (21, true, 5), (23, true, 5), (26, true, 5), (27, true, 5), (28, true, 28), (29, true, 14), (30, true, 5), (33, true, 5), (36, true, 98), (37, true, 38), (38, true, 33), (39, true, 5), (41, true, 33), (42, true, 5), (43, true, 28), (45, true, 28), (48, true, 28), (50, true, 14), (53, true, 14), (56, true, 28), (58, true, 14), (61, true, 14), (63, true, 28), (65, true, 14), (69, true, 14), (70, true, 14), (71, true, 14), (72, true, 11), (73, true, 3), (74, true, 14), (76, true, 14), (78, true, 14), (79, true, 14), (82, true, 14), (83, true, 38), (84, true, 38), (85, true, 10), (86, true, 33), (87, true, 33), (88, true, 33), (89, true, 38), (90, true, 38), (91, true, 38), (92, true, 28), (93, true, 5), (100, true, 5), (102, true, 5), (103, true, 28), (104, false, 14), (105, true, 28), (106, false, 98)])
    (bcert := [(102, false, 14), (108, false, 14), (116, false, 14), (358, false, 4), (364, false, 9), (366, false, 51), (372, false, 9), (374, false, 51), (1380, false, 5), (1381, false, 5), (1382, false, 5), (1384, false, 5), (1388, false, 5), (1390, false, 5), (1396, false, 5), (1398, false, 5), (1400, false, 5), (1412, false, 5), (1413, false, 5), (1414, false, 5), (1444, false, 5), (1445, false, 5), (1446, false, 5), (1476, false, 5), (1477, false, 5), (1478, false, 5), (1508, false, 5), (1509, false, 5), (1510, false, 5), (1540, false, 5), (1541, false, 5), (1542, false, 5), (1572, false, 5), (1573, false, 5), (1574, false, 5), (1604, false, 5), (1605, false, 5), (1606, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
