import ProofLab.Erdos1011N41S9A5L5R255J229T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse2)
    (cert := [(0, true, 1438), (1, true, 1326), (2, true, 1110), (6, true, 118), (7, true, 112), (8, true, 112), (9, true, 258), (11, true, 258), (12, true, 328), (13, true, 258), (15, true, 258), (16, true, 328), (17, true, 78), (18, true, 180), (21, true, 258), (22, true, 328), (23, true, 258), (25, true, 258), (26, true, 328), (27, true, 258), (29, true, 2), (30, true, 178), (31, true, 78), (32, true, 134), (33, true, 194), (34, true, 258), (35, true, 258), (37, true, 328), (38, true, 970), (40, true, 158), (41, true, 156), (43, true, 258), (44, true, 62), (45, true, 266), (47, true, 1110), (48, true, 1110), (49, true, 1110), (51, true, 852), (52, true, 1026), (53, true, 1026), (55, true, 670), (56, true, 412), (57, true, 1026), (58, true, 998), (59, true, 84), (60, true, 70), (61, true, 4894), (64, true, 258), (65, true, 70), (66, true, 70), (67, true, 70), (68, true, 258), (69, true, 70), (70, true, 70), (71, true, 70), (73, true, 970), (75, true, 314), (76, true, 70), (77, true, 70), (78, true, 126), (80, true, 258), (81, true, 70), (82, true, 70), (83, true, 70), (85, true, 970), (87, true, 314), (88, true, 70), (89, true, 70), (90, true, 126), (93, true, 516), (94, true, 454), (96, true, 314), (97, true, 70), (98, true, 70), (99, true, 126), (102, true, 970), (105, true, 56), (107, true, 970), (109, true, 56), (110, true, 126), (112, true, 56), (113, true, 429), (114, true, 1438), (115, true, 1438), (116, true, 1438), (117, true, 1696), (118, true, 1696), (119, true, 1696), (120, true, 1696), (121, true, 726), (122, true, 1696), (123, true, 852), (124, true, 70), (125, true, 258), (126, true, 258), (127, true, 258), (128, true, 258), (129, true, 258), (130, true, 258), (131, true, 258), (132, true, 258), (133, true, 258), (135, true, 258), (136, false, 4894), (137, true, 3274), (138, true, 852)])
    (bcert := [(102, false, 56), (108, false, 56), (116, false, 56), (1380, false, 258), (1381, false, 258), (1382, false, 258), (1384, false, 258), (1388, false, 258), (1390, false, 258), (1396, false, 258), (1398, false, 258), (1412, false, 258), (1414, false, 258), (1416, false, 258), (1444, false, 258), (1446, false, 258), (1448, false, 258), (1476, false, 258), (1478, false, 258), (1480, false, 258), (1508, false, 258), (1510, false, 258), (1512, false, 258), (1540, false, 258), (1542, false, 258), (1544, false, 258), (1572, false, 258), (1574, false, 258), (1576, false, 258), (1604, false, 258), (1606, false, 258), (1608, false, 258)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse2)
    (cert := [(0, true, 33), (2, true, 33), (3, true, 28), (4, true, 28), (5, true, 28), (7, true, 28), (8, true, 28), (10, true, 5), (12, true, 5), (14, true, 5), (16, true, 5), (19, true, 3), (20, true, 2), (22, true, 5), (24, true, 5), (26, true, 5), (28, true, 5), (32, true, 5), (35, true, 5), (36, true, 5), (38, true, 28), (39, true, 14), (42, true, 5), (46, true, 5), (50, true, 112), (52, true, 38), (53, true, 42), (54, true, 5), (56, true, 5), (57, true, 33), (58, true, 5), (62, true, 42), (63, true, 14), (72, true, 28), (74, true, 14), (79, true, 14), (84, true, 28), (86, true, 14), (91, true, 14), (92, true, 28), (95, true, 14), (100, true, 14), (101, true, 28), (103, true, 1), (104, true, 13), (106, true, 28), (108, true, 14), (111, true, 14), (112, true, 14), (114, true, 38), (115, true, 38), (116, true, 38), (117, true, 33), (118, true, 33), (119, true, 33), (120, true, 38), (121, true, 10), (122, true, 38), (123, true, 28), (125, true, 5), (133, true, 5), (134, true, 5), (136, true, 42), (137, false, 14), (138, false, 14), (141, false, 112)])
    (bcert := [(102, false, 14), (108, false, 14), (116, false, 14), (358, false, 4), (366, false, 46), (372, false, 9), (374, false, 51), (1380, false, 5), (1381, false, 5), (1382, false, 5), (1384, false, 5), (1388, false, 5), (1390, false, 5), (1396, false, 5), (1398, false, 5), (1400, false, 5), (1412, false, 5), (1413, false, 5), (1414, false, 5), (1444, false, 5), (1445, false, 5), (1446, false, 5), (1476, false, 5), (1477, false, 5), (1478, false, 5), (1508, false, 5), (1509, false, 5), (1510, false, 5), (1540, false, 5), (1541, false, 5), (1542, false, 5), (1572, false, 5), (1573, false, 5), (1574, false, 5), (1604, false, 5), (1605, false, 5), (1606, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
