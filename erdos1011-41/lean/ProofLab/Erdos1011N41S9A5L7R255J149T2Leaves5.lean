import ProofLab.Erdos1011N41S9A5L7R255J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse5)
    (cert := [(1, true, 1), (2, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (35, true, 1), (37, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (52, true, 1), (53, true, 1), (59, true, 10), (61, true, 2), (63, true, 2), (64, true, 2), (66, true, 4), (69, true, 1), (77, true, 1), (79, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (102, true, 1), (105, true, 1), (108, true, 1), (109, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse5)
    (cert := [(0, true, 135), (3, true, 135), (4, true, 107), (5, true, 9), (6, true, 112), (7, true, 80), (8, true, 116), (9, true, 59), (10, true, 103), (12, true, 19), (13, true, 13), (14, true, 22), (15, true, 13), (18, true, 221), (19, true, 16), (20, true, 13), (21, true, 135), (22, true, 16), (23, true, 13), (24, true, 35), (25, true, 13), (26, true, 20), (27, true, 6), (28, true, 8), (29, true, 12), (30, true, 20), (31, true, 6), (32, true, 26), (33, true, 6), (34, true, 26), (35, true, 50), (36, true, 106), (37, true, 50), (38, true, 9), (39, true, 20), (40, true, 122), (43, true, 50), (44, true, 3), (45, true, 20), (46, true, 3), (47, true, 3), (48, true, 20), (49, true, 22), (50, true, 17), (51, true, 3), (52, true, 50), (53, true, 99), (54, true, 37), (55, true, 46), (56, true, 20), (57, true, 20), (58, true, 6), (60, true, 128), (62, true, 9), (65, true, 80), (67, true, 3), (68, true, 3), (70, true, 3), (71, true, 18), (72, true, 4), (73, true, 7), (74, true, 7), (75, true, 7), (76, true, 13), (78, true, 10), (80, true, 30), (81, true, 112), (82, true, 113), (83, true, 248), (84, true, 122), (85, true, 80), (86, true, 3), (87, true, 13), (88, true, 6), (89, true, 19), (90, true, 6), (91, true, 6), (92, true, 19), (93, true, 7), (94, true, 7), (95, true, 7), (96, true, 13), (97, true, 13), (98, true, 13), (99, true, 6), (100, true, 7), (101, true, 13), (102, true, 221), (103, true, 26), (104, true, 106), (105, true, 122), (106, false, 151), (108, true, 162), (109, true, 128)])
    (bcert := [(1380, false, 13), (1381, false, 13), (1382, false, 13), (1384, false, 13), (1385, false, 13), (1388, false, 13), (1390, false, 13), (1396, false, 13), (1397, false, 6), (1398, false, 7), (1400, false, 6), (1401, false, 6), (1412, false, 13), (1444, false, 13), (1460, false, 7), (1508, false, 13), (1509, false, 13), (1510, false, 13), (1512, false, 13), (1513, false, 13), (1516, false, 13), (1518, false, 13), (1524, false, 6), (1525, false, 6), (1528, false, 6), (1529, false, 6), (1540, false, 13), (1572, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
