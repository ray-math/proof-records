import ProofLab.Erdos1011N41S9A4L7R501J149T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R501J149t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 501 149 2 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R501J149t2_sparse3)
    (cert := [(0, true, 48), (1, true, 78), (2, true, 52), (3, true, 138), (4, true, 88), (5, true, 6), (6, true, 62), (7, true, 94), (8, true, 50), (9, true, 42), (10, true, 6), (11, true, 42), (12, true, 66), (13, true, 88), (14, true, 26), (15, true, 42), (16, true, 42), (17, true, 72), (18, true, 54), (19, true, 54), (20, true, 28), (21, true, 6), (22, true, 132), (23, true, 88), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 8), (28, true, 94), (29, true, 28), (30, true, 28), (31, true, 24), (32, true, 12), (33, true, 26), (34, true, 2), (35, true, 42), (36, true, 6), (37, true, 42), (38, true, 90), (39, true, 90), (40, true, 6), (41, true, 6), (42, true, 2), (43, true, 2), (44, true, 8), (45, true, 84), (46, true, 42), (47, true, 84), (48, true, 42), (49, true, 34), (50, true, 38), (51, true, 4), (52, true, 6), (53, true, 6), (54, true, 4), (55, true, 6), (56, true, 6), (57, true, 2), (58, true, 8), (59, true, 2), (60, true, 42), (61, true, 34), (62, true, 42), (63, true, 34), (64, true, 42), (65, true, 42), (66, true, 27), (67, true, 132), (68, true, 138), (69, true, 138), (70, true, 88), (71, true, 28), (72, true, 16), (73, true, 6), (74, true, 8), (75, true, 8), (76, true, 6), (77, true, 4), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 2), (85, true, 6), (86, true, 6), (87, true, 88), (88, true, 94)])
    (bcert := [(1126, false, 8), (1132, false, 8), (1133, false, 8), (1142, false, 8), (1158, false, 8), (1164, false, 8), (1190, false, 8), (1196, false, 8), (1254, false, 8), (1260, false, 8), (1261, false, 2), (1270, false, 8), (1382, false, 8), (1388, false, 8), (1389, false, 2), (1398, false, 2), (1414, false, 8), (1420, false, 8), (1446, false, 8), (1452, false, 8), (1510, false, 2), (1516, false, 2), (1526, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R501J149t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
