import ProofLab.Erdos1011N41S9A5L5R255J229T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse3)
    (cert := [(0, true, 397), (2, true, 767), (3, true, 670), (4, true, 300), (5, true, 300), (6, true, 397), (7, true, 397), (8, true, 97), (9, true, 97), (10, true, 97), (11, true, 97), (13, true, 97), (14, true, 97), (16, true, 97), (19, true, 97), (20, true, 97), (21, true, 97), (23, true, 370), (27, true, 57), (28, true, 40), (30, true, 49), (32, true, 48), (34, true, 165), (35, true, 75), (37, true, 97), (39, true, 97), (42, true, 300), (43, true, 494), (44, true, 510), (45, true, 720), (46, true, 397), (50, true, 1133), (51, true, 833), (53, true, 165), (55, true, 75), (58, true, 75), (59, true, 30), (60, true, 135), (61, true, 75), (62, true, 75), (65, true, 165), (66, true, 75), (68, true, 75), (70, true, 165), (71, true, 9), (73, true, 66), (74, true, 105), (75, true, 60), (77, true, 75), (79, true, 75), (80, true, 60), (81, true, 75), (82, true, 15), (83, true, 494), (84, true, 494), (85, true, 494), (86, true, 767), (87, true, 397), (88, true, 767), (89, true, 494), (90, true, 699), (91, true, 494), (92, true, 300), (93, true, 97), (94, true, 97), (95, true, 97), (96, true, 1133), (97, false, 75), (98, false, 833), (100, false, 370), (101, true, 300)])
    (bcert := [(102, false, 210), (108, false, 210), (110, false, 23), (116, false, 210), (118, false, 23), (358, false, 16), (372, false, 113), (374, false, 720), (1380, false, 97), (1381, false, 97), (1382, false, 97), (1384, false, 97), (1388, false, 97), (1390, false, 97), (1396, false, 97), (1398, false, 97), (1400, false, 97), (1412, false, 97), (1413, false, 97), (1414, false, 97), (1444, false, 97), (1445, false, 97), (1446, false, 97), (1476, false, 97), (1477, false, 97), (1478, false, 97), (1508, false, 97), (1509, false, 97), (1510, false, 97), (1540, false, 97), (1541, false, 97), (1542, false, 97), (1572, false, 97), (1573, false, 97), (1574, false, 97), (1604, false, 97), (1605, false, 97), (1606, false, 97)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse3)
    (cert := [(0, true, 73), (1, true, 17), (2, true, 260), (4, true, 67), (6, true, 56), (7, true, 56), (8, true, 29), (9, true, 29), (10, true, 29), (12, true, 29), (13, true, 29), (15, true, 29), (17, true, 29), (18, true, 29), (20, true, 29), (21, true, 14), (22, true, 15), (24, true, 231), (25, true, 231), (26, true, 23), (29, true, 29), (31, true, 29), (33, true, 32), (36, true, 16), (37, true, 20), (38, true, 9), (40, true, 29), (41, true, 187), (43, true, 72), (44, true, 72), (45, true, 100), (46, true, 72), (47, true, 17), (48, true, 30), (49, true, 1), (50, true, 143), (51, true, 99), (52, true, 12), (54, true, 20), (55, true, 12), (56, true, 4), (57, true, 16), (59, true, 12), (60, true, 20), (61, true, 16), (63, true, 16), (64, true, 32), (66, true, 16), (67, true, 16), (69, true, 32), (71, true, 1), (72, true, 15), (75, true, 24), (76, true, 8), (77, true, 16), (78, true, 16), (80, true, 6), (81, true, 16), (83, true, 70), (84, true, 102), (85, true, 102), (86, true, 260), (87, true, 260), (88, true, 260), (89, true, 289), (90, true, 289), (91, true, 312), (92, true, 44), (93, true, 29), (94, true, 29), (95, true, 29), (96, true, 143), (97, false, 203), (98, false, 99), (99, false, 23), (100, true, 462)])
    (bcert := [(102, false, 28), (108, false, 28), (116, false, 28), (374, false, 52), (1380, false, 29), (1381, false, 29), (1382, false, 29), (1384, false, 29), (1388, false, 29), (1390, false, 29), (1396, false, 29), (1398, false, 29), (1400, false, 29), (1412, false, 29), (1413, false, 29), (1414, false, 29), (1444, false, 29), (1445, false, 29), (1446, false, 29), (1476, false, 29), (1477, false, 29), (1478, false, 29), (1508, false, 29), (1509, false, 29), (1510, false, 29), (1540, false, 29), (1541, false, 29), (1542, false, 29), (1572, false, 29), (1573, false, 29), (1574, false, 29), (1604, false, 29), (1605, false, 29), (1606, false, 29)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
