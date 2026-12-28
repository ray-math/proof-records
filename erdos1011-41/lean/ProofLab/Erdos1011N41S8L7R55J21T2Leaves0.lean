import ProofLab.Erdos1011N41S8L7R55J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R55J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 55 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 55 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R55J21t2_sparse0)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 6), (5, true, 4), (6, true, 8), (7, true, 6), (8, true, 2), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 4), (13, true, 2), (14, true, 4), (15, true, 2), (16, true, 6), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 4), (22, true, 6), (23, true, 4), (24, true, 2), (25, true, 3), (26, true, 6), (27, true, 4), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2)])
    (bcert := [(1188, false, 2), (1190, false, 2), (1192, false, 2), (1204, false, 2), (1208, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1268, false, 2), (1284, false, 2), (1286, false, 2), (1316, false, 2), (1318, false, 2), (1332, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R55J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
