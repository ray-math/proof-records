import ProofLab.Erdos1011N41S8L7R183J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R183J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 183 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 183 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R183J149t2_sparse0)
    (cert := [(0, true, 27), (1, true, 4), (2, true, 23), (3, true, 10), (4, true, 10), (5, true, 16), (6, true, 13), (7, true, 1), (8, true, 3), (9, true, 13), (10, true, 16), (11, true, 8), (12, true, 4), (13, true, 20), (14, true, 1), (15, true, 16), (16, true, 4), (17, true, 6), (18, true, 7), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 5), (23, true, 3), (24, true, 3), (25, true, 1), (26, true, 6), (27, true, 10), (28, true, 8), (29, true, 19), (30, true, 22), (31, true, 6), (32, true, 26), (33, true, 6), (34, true, 16), (35, true, 1), (36, true, 5), (37, true, 3), (38, true, 3), (39, true, 1), (40, true, 3), (41, true, 13), (42, true, 3), (43, true, 13), (44, true, 1), (45, true, 4)])
    (bcert := [(140, false, 3), (1132, false, 13), (1133, false, 13), (1134, false, 13), (1164, false, 13), (1166, false, 13), (1188, false, 3), (1190, false, 3), (1192, false, 3), (1204, false, 3), (1208, false, 3), (1260, false, 13), (1261, false, 8), (1262, false, 13), (1316, false, 3), (1320, false, 2), (1332, false, 2), (1336, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R183J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
