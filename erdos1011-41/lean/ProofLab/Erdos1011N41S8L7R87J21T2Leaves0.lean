import ProofLab.Erdos1011N41S8L7R87J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R87J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 87 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 87 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R87J21t2_sparse0)
    (cert := [(0, true, 78), (1, true, 78), (2, true, 26), (3, true, 24), (4, true, 28), (5, true, 78), (6, true, 76), (7, true, 28), (8, true, 54), (9, true, 2), (10, true, 54), (11, true, 28), (12, true, 26), (13, true, 54), (14, true, 26), (15, true, 26), (16, true, 2), (17, true, 26), (18, true, 26), (19, true, 4), (20, true, 18), (21, true, 72), (22, true, 18), (23, true, 26), (24, true, 28), (25, true, 27), (26, true, 28), (27, true, 26), (28, true, 46), (29, true, 2), (30, true, 42), (31, true, 4), (32, true, 2), (33, true, 4), (34, true, 46)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1134, false, 4), (1156, false, 42), (1157, false, 42), (1158, false, 42), (1160, false, 42), (1161, false, 42), (1196, false, 4), (1198, false, 4), (1252, false, 46), (1253, false, 46), (1254, false, 46), (1256, false, 46), (1257, false, 46), (1260, false, 4), (1261, false, 2), (1262, false, 4), (1268, false, 46), (1270, false, 40), (1284, false, 42), (1285, false, 40), (1286, false, 42), (1288, false, 40), (1289, false, 40), (1316, false, 46), (1318, false, 42), (1332, false, 46), (1334, false, 40)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R87J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
