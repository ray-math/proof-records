import ProofLab.Erdos1011N41S10A5L7R247J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J21t3_sparse0)
    (cert := [(0, true, 1), (1, true, 3), (2, true, 4), (3, true, 2), (4, true, 2), (5, true, 1), (6, true, 3), (7, true, 3), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 1), (12, true, 4), (13, true, 4), (14, true, 3), (15, true, 3), (16, true, 20), (17, true, 7), (18, true, 7), (19, true, 7), (20, true, 3), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 7), (28, true, 1), (29, true, 7), (30, true, 7), (31, true, 2), (32, true, 4), (33, true, 7), (34, true, 4), (35, true, 4), (36, true, 5), (37, true, 7), (38, true, 3), (39, true, 7), (40, true, 7), (41, true, 12), (42, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
