import ProofLab.Erdos1011N41S9A4L7R247J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t3_sparse0)
    (cert := [(0, true, 43), (1, true, 2), (2, true, 30), (3, true, 40), (4, true, 24), (5, true, 3), (6, true, 38), (7, true, 25), (8, true, 26), (9, true, 28), (10, true, 29), (11, true, 119), (13, true, 8), (14, true, 8), (15, true, 9), (16, true, 8), (17, true, 2), (18, true, 5), (19, true, 7), (20, true, 24), (21, true, 202), (22, true, 5), (23, true, 16), (24, true, 5), (25, true, 5), (26, true, 9), (27, true, 14), (28, true, 16), (29, true, 90), (30, true, 7), (31, true, 7), (32, true, 2), (33, true, 8), (34, true, 32), (35, true, 24), (36, true, 8), (37, true, 2), (38, true, 2), (39, true, 4), (40, true, 28), (41, true, 9), (42, true, 16), (44, true, 8), (45, true, 5), (46, true, 9), (47, true, 23), (48, true, 14), (49, true, 2), (50, true, 7), (51, true, 24), (52, true, 19), (53, true, 10), (54, true, 7), (55, true, 24), (56, true, 24), (57, true, 2), (58, true, 7), (59, true, 9), (60, true, 7), (61, true, 9), (62, true, 7), (63, true, 7), (64, true, 8), (66, true, 4), (67, true, 40), (68, true, 16), (69, true, 128), (70, true, 45), (71, true, 24), (72, true, 7), (73, true, 9), (74, true, 5), (75, true, 7), (76, true, 9), (77, true, 14), (78, true, 16), (79, true, 7), (80, true, 7), (81, true, 2), (82, true, 2), (83, true, 9), (84, true, 5), (85, true, 7), (86, true, 5), (87, true, 7), (88, true, 2), (89, true, 7), (90, true, 9), (91, true, 7), (92, true, 9), (93, true, 7), (94, true, 7), (95, true, 7), (96, true, 7), (97, true, 5), (98, true, 7), (99, true, 2), (100, false, 202), (101, false, 92)])
    (bcert := [(1380, false, 7), (1381, false, 7), (1382, false, 7), (1384, false, 7), (1385, false, 5), (1396, false, 7), (1397, false, 2), (1412, false, 7), (1414, false, 7), (1444, false, 7), (1446, false, 7), (1508, false, 7), (1509, false, 2), (1524, false, 7), (1525, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R247J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 247 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R247J149t3_sparse0)
    (cert := [(12, true, 2), (43, true, 5), (47, true, 3), (49, true, 2), (65, true, 1), (102, false, 6)])
    (bcert := [(110, false, 1), (140, false, 1), (172, false, 1), (358, false, 1), (366, false, 3), (388, false, 1), (396, false, 3), (398, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
