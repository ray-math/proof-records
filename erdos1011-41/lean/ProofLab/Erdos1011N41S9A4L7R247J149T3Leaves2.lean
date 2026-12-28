import ProofLab.Erdos1011N41S9A4L7R247J149T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t3_sparse2)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (12, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (26, true, 18), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 6), (37, true, 2), (39, true, 2), (43, true, 2), (44, true, 2), (47, true, 6), (51, true, 2), (52, true, 2), (53, true, 2), (55, true, 6), (58, true, 2), (59, true, 2), (60, true, 2), (65, true, 3), (68, true, 2), (70, true, 2), (86, true, 2), (87, false, 18)])
    (bcert := [(396, false, 2), (428, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t3_sparse2)
    (cert := [(0, true, 62), (1, true, 21), (2, true, 18), (3, true, 39), (4, true, 27), (5, true, 30), (6, true, 59), (7, true, 42), (8, true, 36), (9, true, 12), (10, true, 45), (11, true, 14), (13, true, 9), (14, true, 9), (15, true, 9), (16, true, 3), (17, true, 3), (19, true, 42), (21, true, 42), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (27, true, 56), (28, true, 9), (29, true, 3), (31, true, 18), (32, true, 33), (34, true, 28), (35, true, 14), (36, true, 9), (37, true, 3), (38, true, 12), (39, true, 36), (40, true, 3), (41, true, 18), (42, true, 9), (43, true, 15), (44, true, 36), (45, true, 12), (46, true, 6), (48, true, 28), (49, true, 14), (50, true, 3), (51, true, 39), (53, true, 6), (54, true, 3), (56, true, 42), (57, true, 3), (59, true, 42), (61, true, 3), (62, true, 3), (63, true, 6), (64, true, 9), (65, true, 12), (66, true, 41), (67, true, 20), (68, true, 62), (69, true, 59), (70, true, 42), (71, true, 3), (72, true, 6), (73, true, 6), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 6), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 42), (87, true, 56)])
    (bcert := [(1380, false, 3), (1381, false, 3), (1382, false, 3), (1384, false, 3), (1385, false, 3), (1396, false, 3), (1412, false, 3), (1414, false, 3), (1444, false, 3), (1446, false, 3), (1460, false, 3), (1508, false, 3), (1509, false, 3), (1512, false, 3), (1513, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
