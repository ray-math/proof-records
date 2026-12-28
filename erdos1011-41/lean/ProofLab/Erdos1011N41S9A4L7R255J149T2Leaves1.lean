import ProofLab.Erdos1011N41S9A4L7R255J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R255J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R255J149t2_sparse1)
    (cert := [(0, true, 246), (2, true, 51), (5, true, 229), (6, true, 61), (7, true, 15), (9, true, 157), (10, true, 84), (11, true, 196), (13, true, 173), (14, true, 173), (15, true, 17), (16, true, 33), (17, true, 23), (18, true, 28), (19, true, 61), (21, true, 84), (22, true, 869), (24, true, 89), (25, true, 33), (26, true, 89), (27, true, 89), (28, true, 33), (29, true, 122), (30, true, 33), (31, true, 23), (32, true, 23), (33, true, 23), (35, true, 23), (36, true, 134), (37, true, 81), (38, true, 81), (39, true, 5), (40, true, 73), (41, true, 50), (42, true, 34), (43, true, 81), (44, true, 78), (46, true, 19), (47, true, 59), (48, true, 69), (49, true, 9), (50, true, 140), (51, true, 78), (53, true, 78), (54, true, 39), (55, true, 39), (56, true, 84), (57, true, 56), (58, true, 67), (59, true, 17), (61, true, 84), (62, true, 33), (63, true, 89), (64, true, 33), (65, true, 89), (66, true, 33), (69, true, 39), (70, true, 3), (71, true, 73), (72, true, 157), (73, true, 157), (74, true, 246), (75, true, 84), (76, true, 56), (77, true, 56), (79, true, 33), (80, true, 89), (81, true, 33), (82, true, 89), (83, true, 33), (86, true, 23), (87, true, 33), (89, true, 33), (90, true, 56), (91, true, 59), (92, true, 134), (93, false, 869)])
    (bcert := [(1380, false, 56), (1381, false, 56), (1382, false, 56), (1384, false, 56), (1385, false, 56), (1388, false, 56), (1389, false, 33), (1390, false, 56), (1396, false, 56), (1412, false, 56), (1414, false, 56), (1420, false, 56), (1422, false, 56), (1444, false, 56), (1446, false, 23), (1452, false, 23), (1454, false, 23), (1460, false, 56), (1508, false, 56), (1524, false, 56), (1572, false, 56), (1588, false, 56)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R255J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 2 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R255J149t2_sparse1)
    (cert := [(0, true, 374), (1, true, 51), (2, true, 408), (3, true, 272), (4, true, 136), (5, true, 510), (6, true, 102), (8, true, 153), (9, true, 595), (10, true, 408), (11, true, 510), (12, true, 255), (13, true, 459), (15, true, 136), (17, true, 51), (20, true, 51), (21, true, 408), (23, true, 408), (31, true, 102), (32, true, 102), (33, true, 102), (34, true, 102), (36, true, 544), (37, true, 273), (38, true, 273), (40, true, 138), (41, true, 136), (42, true, 272), (43, true, 273), (44, true, 42), (45, true, 96), (46, true, 48), (47, true, 90), (49, true, 138), (50, true, 459), (51, true, 132), (52, true, 6), (53, true, 138), (54, true, 123), (55, true, 15), (56, true, 408), (58, true, 272), (59, true, 136), (60, true, 51), (61, true, 408), (67, true, 51), (68, true, 51), (69, true, 69), (70, true, 135), (72, true, 646), (73, true, 646), (74, true, 595), (75, true, 408), (76, true, 51), (78, true, 51), (84, true, 51), (85, true, 51), (86, true, 51), (88, true, 51), (91, true, 186), (92, true, 544), (93, true, 408)])
    (bcert := [(1380, false, 51), (1381, false, 51), (1382, false, 51), (1384, false, 51), (1385, false, 51), (1388, false, 51), (1390, false, 51), (1396, false, 51), (1412, false, 51), (1414, false, 51), (1420, false, 51), (1422, false, 51), (1444, false, 51), (1446, false, 51), (1452, false, 51), (1454, false, 51), (1460, false, 51), (1508, false, 51), (1509, false, 51), (1512, false, 51), (1513, false, 51)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R255J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
