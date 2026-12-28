import ProofLab.Erdos1011N41S9A4L9R477J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l9_R477J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 9 4 55 17 0 477 85 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 9 4 55 17 0 477 85 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l9_R477J85t2_sparse0)
    (cert := [(0, true, 32), (1, true, 32), (2, true, 8), (3, true, 24), (4, true, 8), (5, true, 16), (6, true, 12), (7, true, 10), (8, true, 10), (9, true, 3), (10, true, 14), (11, true, 16), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 20), (16, true, 10), (17, true, 4), (18, true, 8), (19, true, 4), (20, true, 10), (21, true, 6), (22, true, 10), (23, true, 14), (24, true, 5), (25, true, 20), (26, true, 10), (27, true, 4), (28, true, 10), (29, true, 14), (30, true, 10), (31, true, 6), (32, true, 8), (33, true, 20), (34, true, 4), (35, true, 4), (36, true, 10), (37, true, 12), (38, true, 24), (39, true, 24), (40, true, 8), (41, true, 4), (42, true, 3), (43, true, 16), (44, true, 1), (45, true, 2), (46, true, 1), (47, true, 8), (48, true, 8), (49, true, 3), (50, true, 4), (51, true, 2), (52, true, 1), (53, true, 4), (54, true, 3)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1156, false, 8), (1157, false, 8), (1160, false, 8), (1161, false, 8), (1164, false, 8), (1165, false, 5), (1190, false, 8), (1206, false, 4), (1254, false, 8), (1262, false, 8), (1284, false, 8), (1292, false, 8), (1382, false, 8), (1390, false, 8), (1412, false, 8), (1420, false, 8), (1446, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l9_R477J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
