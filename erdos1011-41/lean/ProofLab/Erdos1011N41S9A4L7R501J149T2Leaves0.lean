import ProofLab.Erdos1011N41S9A4L7R501J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R501J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R501J149t2_sparse0)
    (cert := [(0, true, 110), (1, true, 30), (2, true, 80), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 60), (7, true, 45), (8, true, 4), (9, true, 44), (10, true, 23), (11, true, 68), (12, true, 45), (13, true, 45), (14, true, 30), (15, true, 27), (16, true, 27), (17, true, 90), (18, true, 210), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 42), (23, true, 30), (24, true, 8), (25, true, 210), (26, true, 45), (27, true, 36), (28, true, 92), (29, true, 7), (30, true, 30), (31, true, 30), (32, true, 60), (33, true, 60), (34, true, 22), (35, true, 40), (36, true, 50), (38, true, 20), (39, true, 90), (40, true, 20), (41, true, 20), (42, true, 18), (43, true, 60), (44, true, 60), (45, true, 22), (46, true, 60), (47, true, 22), (48, true, 20), (49, true, 20), (50, true, 10), (51, true, 10), (52, true, 45), (53, true, 110), (54, true, 20), (55, true, 110), (56, true, 110), (57, true, 30), (58, true, 4), (59, true, 76), (60, true, 38), (61, true, 38), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 18), (66, true, 38), (67, true, 38), (68, true, 20), (69, true, 18), (70, true, 38), (71, false, 210), (72, false, 210)])
    (bcert := [(140, false, 45), (174, false, 51), (358, false, 45), (1126, false, 38), (1132, false, 38), (1133, false, 38), (1142, false, 38), (1158, false, 38), (1164, false, 38), (1190, false, 38), (1196, false, 38), (1254, false, 38), (1260, false, 38), (1261, false, 38), (1270, false, 38), (1382, false, 38), (1388, false, 38), (1389, false, 20), (1398, false, 20), (1414, false, 38), (1420, false, 38), (1446, false, 38), (1452, false, 38), (1510, false, 20), (1516, false, 20), (1517, false, 20), (1526, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R501J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R501J149t2_sparse0)
    (cert := [(6, true, 2), (37, true, 2), (39, true, 2), (52, true, 1), (73, false, 2)])
    (bcert := [(134, false, 1), (140, false, 1), (142, false, 3), (166, false, 1), (172, false, 1), (174, false, 3), (249, false, 2), (358, false, 1), (364, false, 1), (366, false, 3), (398, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R501J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
