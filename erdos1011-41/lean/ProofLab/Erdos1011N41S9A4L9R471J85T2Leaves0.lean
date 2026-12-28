import ProofLab.Erdos1011N41S9A4L9R471J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l9_R471J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 9 4 55 17 0 471 85 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 9 4 55 17 0 471 85 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l9_R471J85t2_sparse0)
    (cert := [(0, true, 48), (1, true, 28), (2, true, 40), (3, true, 48), (4, true, 8), (5, true, 42), (6, true, 14), (8, true, 28), (9, true, 28), (10, true, 34), (13, true, 6), (14, true, 10), (15, true, 32), (17, true, 102), (19, true, 2), (20, true, 8), (22, true, 20), (23, true, 28), (24, true, 14), (27, true, 8), (29, true, 38), (30, true, 4), (31, true, 8), (32, true, 8), (35, true, 8), (36, true, 16), (37, true, 8), (39, true, 8), (41, true, 18), (42, true, 24), (44, true, 12), (45, true, 6), (47, true, 32), (49, true, 21), (50, true, 48), (51, true, 28), (52, true, 8), (53, true, 8), (54, true, 26), (55, true, 6), (56, true, 2), (57, true, 16), (58, true, 6), (59, true, 16), (60, true, 10), (61, true, 4), (62, true, 12), (63, true, 6), (64, true, 6), (65, true, 4), (66, false, 102)])
    (bcert := [(1132, false, 10), (1133, false, 10), (1134, false, 10), (1156, false, 16), (1157, false, 16), (1158, false, 16), (1160, false, 16), (1161, false, 16), (1196, false, 10), (1260, false, 10), (1262, false, 10), (1284, false, 16), (1286, false, 16), (1388, false, 10), (1390, false, 10), (1412, false, 16), (1414, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l9_R471J85t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 9 4 55 17 0 471 85 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 9 4 55 17 0 471 85 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l9_R471J85t2_sparse0)
    (cert := [(0, true, 18), (1, true, 8), (3, true, 18), (4, true, 2), (6, true, 32), (7, true, 2), (8, true, 3), (9, true, 10), (10, true, 8), (11, true, 5), (12, true, 5), (14, true, 1), (15, true, 9), (16, true, 5), (18, true, 24), (19, true, 2), (20, true, 2), (21, true, 22), (23, true, 10), (25, true, 5), (26, true, 8), (28, true, 5), (29, true, 9), (30, true, 6), (31, true, 2), (32, true, 2), (33, true, 10), (34, true, 5), (35, true, 8), (38, true, 5), (39, true, 2), (40, true, 13), (41, true, 1), (42, true, 1), (43, true, 10), (46, true, 8), (48, true, 5), (50, true, 18), (51, true, 10), (52, true, 2), (53, true, 2), (54, true, 14), (56, true, 2), (57, true, 4), (59, true, 10), (60, true, 4), (61, true, 4), (62, true, 6), (65, true, 4), (66, true, 24), (67, false, 30)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1134, false, 4), (1156, false, 10), (1157, false, 10), (1158, false, 10), (1160, false, 10), (1161, false, 10), (1196, false, 4), (1260, false, 4), (1262, false, 4), (1284, false, 10), (1285, false, 6), (1286, false, 10), (1288, false, 6), (1289, false, 6), (1388, false, 4), (1390, false, 4), (1412, false, 10), (1414, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l9_R471J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
