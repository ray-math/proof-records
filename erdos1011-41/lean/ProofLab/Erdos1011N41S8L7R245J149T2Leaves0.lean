import ProofLab.Erdos1011N41S8L7R245J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J149t2_sparse0)
    (cert := [(0, true, 8), (1, true, 6), (2, true, 4), (3, true, 2), (4, true, 4), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (16, true, 4), (17, true, 8), (18, true, 8), (19, true, 2), (20, true, 4), (21, true, 4), (22, true, 4)])
    (bcert := [(1126, false, 4), (1132, false, 4), (1133, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1164, false, 4), (1166, false, 4), (1190, false, 4), (1196, false, 4), (1198, false, 4), (1206, false, 4), (1254, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
