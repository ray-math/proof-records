import ProofLab.Erdos1011N41S9A4L7R501J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R501J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R501J149t2_sparse1)
    (cert := [(0, true, 31), (1, true, 13), (2, true, 20), (3, true, 12), (4, true, 13), (5, true, 20), (6, true, 28), (7, true, 12), (8, true, 28), (9, true, 4), (10, true, 60), (11, true, 5), (12, true, 16), (13, true, 36), (14, true, 36), (15, true, 16), (16, true, 36), (17, true, 36), (18, true, 5), (19, true, 44), (20, true, 31), (21, true, 13), (22, true, 28), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 8), (27, true, 5), (28, true, 5), (29, true, 8), (30, true, 5), (31, true, 28), (32, true, 44), (33, true, 44), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 5), (39, true, 36), (40, true, 8), (42, true, 8), (43, true, 5), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 5), (48, true, 8), (49, true, 5), (50, true, 8), (51, true, 5), (52, true, 8), (53, true, 5), (54, true, 8), (56, true, 44), (57, true, 44), (58, true, 44), (59, true, 31), (60, true, 28), (61, true, 5), (62, true, 5), (63, true, 6), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (69, true, 3), (70, false, 28), (71, true, 28), (72, true, 36)])
    (bcert := [(1126, false, 3), (1132, false, 3), (1133, false, 3), (1142, false, 3), (1158, false, 3), (1164, false, 3), (1190, false, 3), (1196, false, 3), (1254, false, 3), (1260, false, 3), (1261, false, 3), (1270, false, 3), (1382, false, 3), (1388, false, 3), (1389, false, 3), (1398, false, 3), (1414, false, 3), (1420, false, 3), (1446, false, 3), (1452, false, 3), (1510, false, 3), (1516, false, 3), (1517, false, 3), (1526, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R501J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R501J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R501J149t2_sparse1)
    (cert := [(10, true, 2), (38, true, 2), (41, true, 2), (55, true, 1), (72, false, 2)])
    (bcert := [(134, false, 1), (140, false, 1), (142, false, 3), (166, false, 1), (172, false, 1), (174, false, 3), (249, false, 2), (358, false, 1), (364, false, 1), (366, false, 3), (398, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R501J149t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
