import ProofLab.Erdos1011N41S9A4L7R501J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R501J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R501J149t2_sparse2)
    (cert := [(0, true, 18), (2, true, 15), (4, true, 11), (6, true, 15), (7, true, 45), (9, true, 77), (13, true, 20), (14, true, 36), (15, true, 36), (18, true, 24), (19, true, 34), (20, true, 34), (21, true, 2), (22, true, 37), (23, true, 55), (24, true, 15), (29, true, 15), (30, true, 4), (31, true, 90), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 19), (36, true, 2), (39, true, 46), (40, true, 46), (41, true, 120), (43, true, 5), (44, true, 5), (45, true, 10), (47, true, 10), (51, true, 25), (52, true, 15), (53, true, 15), (55, true, 30), (56, true, 11), (57, true, 30), (58, true, 9), (59, true, 10), (60, true, 10), (63, true, 5), (65, true, 5), (67, true, 30), (68, true, 11), (69, true, 30), (70, true, 11), (71, true, 30), (73, true, 46), (74, true, 40), (75, true, 55), (76, true, 55), (77, true, 55), (78, true, 15), (79, true, 2), (81, true, 38), (82, true, 19), (83, true, 19), (85, true, 9), (86, true, 9), (89, true, 9), (90, true, 9), (91, true, 19), (92, true, 19), (93, true, 19), (95, true, 10), (96, true, 9), (97, true, 15), (98, false, 90), (99, true, 25), (100, false, 120)])
    (bcert := [(1126, false, 19), (1132, false, 19), (1133, false, 19), (1142, false, 19), (1158, false, 19), (1164, false, 19), (1190, false, 19), (1196, false, 19), (1254, false, 19), (1260, false, 19), (1261, false, 19), (1270, false, 19), (1382, false, 19), (1388, false, 19), (1389, false, 10), (1398, false, 10), (1414, false, 19), (1420, false, 19), (1446, false, 19), (1452, false, 19), (1510, false, 10), (1516, false, 10), (1517, false, 10), (1526, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R501J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R501J149t2_sparse2)
    (cert := [(0, true, 74), (1, true, 220), (3, true, 176), (4, true, 148), (5, true, 220), (6, true, 220), (8, true, 216), (9, true, 322), (10, true, 22), (11, true, 22), (12, true, 80), (13, true, 160), (14, true, 202), (15, true, 202), (16, true, 22), (17, true, 22), (19, true, 282), (20, true, 282), (22, true, 234), (23, true, 308), (24, true, 4), (25, true, 80), (26, true, 80), (27, true, 56), (28, true, 24), (29, true, 56), (30, true, 28), (35, true, 4), (37, true, 22), (38, true, 22), (39, true, 282), (40, true, 282), (42, true, 220), (43, true, 44), (44, true, 44), (46, true, 88), (48, true, 88), (49, true, 84), (50, true, 44), (51, true, 264), (54, true, 44), (58, true, 4), (59, true, 88), (61, true, 88), (62, true, 84), (64, true, 44), (65, true, 44), (66, true, 84), (72, true, 22), (73, true, 249), (74, true, 88), (75, true, 308), (76, true, 308), (77, true, 308), (78, true, 220), (80, true, 80), (81, true, 8), (82, true, 4), (83, true, 4), (84, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (91, true, 4), (92, true, 4), (94, true, 4), (95, true, 4), (97, true, 4), (99, true, 264), (100, true, 220)])
    (bcert := [(1126, false, 4), (1132, false, 4), (1133, false, 4), (1142, false, 4), (1158, false, 4), (1164, false, 4), (1190, false, 4), (1196, false, 4), (1254, false, 4), (1260, false, 4), (1261, false, 4), (1270, false, 4), (1382, false, 4), (1388, false, 4), (1414, false, 4), (1420, false, 4), (1446, false, 4), (1452, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R501J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
