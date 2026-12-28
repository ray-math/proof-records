import ProofLab.Erdos1011N41S9A5L5R255J229T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse5)
    (cert := [(0, true, 20), (1, true, 70), (3, true, 90), (4, true, 70), (5, true, 70), (7, true, 56), (8, true, 56), (10, true, 20), (13, true, 20), (15, true, 20), (17, true, 20), (20, true, 20), (22, true, 10), (23, true, 10), (25, true, 20), (27, true, 20), (29, true, 20), (34, true, 20), (36, true, 10), (37, true, 10), (38, true, 20), (39, true, 42), (43, true, 20), (47, true, 20), (52, true, 70), (53, true, 98), (54, true, 90), (55, true, 34), (58, true, 90), (59, true, 34), (60, true, 12), (62, true, 70), (63, true, 70), (67, true, 14), (68, true, 28), (73, true, 42), (77, true, 42), (81, true, 42), (83, true, 14), (85, true, 28), (88, true, 14), (90, true, 21), (91, true, 110), (92, true, 110), (93, true, 68), (94, true, 90), (95, true, 90), (96, true, 90), (97, true, 110), (98, true, 110), (99, true, 110), (100, true, 70), (101, true, 20), (109, true, 20), (110, true, 20), (112, true, 70), (114, true, 70), (115, true, 70)])
    (bcert := [(102, false, 28), (108, false, 28), (116, false, 28), (364, false, 8), (366, false, 92), (372, false, 8), (374, false, 80), (1380, false, 20), (1381, false, 20), (1382, false, 20), (1384, false, 20), (1388, false, 20), (1390, false, 20), (1396, false, 20), (1398, false, 20), (1400, false, 20), (1412, false, 20), (1413, false, 20), (1414, false, 20), (1444, false, 20), (1445, false, 20), (1446, false, 20), (1476, false, 20), (1477, false, 20), (1478, false, 20), (1508, false, 20), (1509, false, 20), (1510, false, 20), (1540, false, 20), (1541, false, 20), (1542, false, 20), (1572, false, 20), (1573, false, 20), (1574, false, 20), (1604, false, 20), (1605, false, 20), (1606, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse5)
    (cert := [(0, true, 474), (2, true, 418), (3, true, 380), (6, true, 24), (7, true, 56), (8, true, 56), (9, true, 94), (11, true, 94), (12, true, 94), (14, true, 94), (15, true, 16), (16, true, 78), (17, true, 94), (18, true, 4), (19, true, 90), (21, true, 94), (22, true, 94), (24, true, 94), (26, true, 94), (27, true, 94), (28, true, 94), (30, true, 90), (31, true, 4), (32, true, 86), (33, true, 8), (35, true, 94), (36, true, 94), (38, true, 94), (40, true, 310), (41, true, 98), (42, true, 24), (44, true, 94), (45, true, 12), (46, true, 82), (48, true, 380), (49, true, 380), (50, true, 380), (51, true, 1222), (53, true, 338), (54, true, 338), (56, true, 230), (57, true, 136), (58, true, 338), (59, true, 324), (61, true, 42), (62, true, 286), (64, true, 94), (65, true, 94), (66, true, 310), (69, true, 122), (70, true, 28), (71, true, 94), (72, true, 132), (73, true, 178), (74, true, 122), (75, true, 28), (76, true, 202), (77, true, 108), (78, true, 122), (79, true, 28), (80, true, 310), (82, true, 28), (83, true, 80), (84, true, 230), (86, true, 28), (87, true, 28), (89, true, 28), (90, true, 127), (91, true, 474), (92, true, 474), (93, true, 474), (94, true, 568), (95, true, 568), (96, true, 568), (97, true, 568), (98, true, 258), (99, true, 568), (100, true, 286), (101, true, 94), (102, true, 94), (103, true, 94), (104, true, 94), (105, true, 94), (106, true, 94), (107, true, 94), (108, true, 94), (109, true, 94), (111, true, 94), (112, true, 286), (113, true, 1112), (114, false, 1222)])
    (bcert := [(102, false, 28), (108, false, 28), (116, false, 28), (1380, false, 94), (1381, false, 94), (1382, false, 94), (1384, false, 94), (1388, false, 94), (1390, false, 94), (1396, false, 94), (1398, false, 94), (1412, false, 94), (1414, false, 94), (1416, false, 94), (1444, false, 94), (1446, false, 94), (1448, false, 94), (1476, false, 94), (1478, false, 94), (1480, false, 94), (1508, false, 94), (1510, false, 94), (1512, false, 94), (1540, false, 94), (1542, false, 94), (1544, false, 94), (1572, false, 94), (1574, false, 94), (1576, false, 94), (1604, false, 94), (1606, false, 94), (1608, false, 94)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
