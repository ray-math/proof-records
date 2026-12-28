import ProofLab.Erdos1011N41S10A5L7R447J393T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J393t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 393 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 393 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J393t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 3), (14, true, 3), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 20), (21, true, 30), (22, true, 20), (23, true, 10), (24, true, 20), (25, true, 30), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 1), (33, true, 2), (34, true, 3), (35, true, 3), (36, true, 7), (37, true, 8), (38, true, 7), (39, true, 1), (40, true, 3), (41, true, 9), (42, true, 7), (43, true, 7), (44, true, 3), (45, true, 7), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 7), (52, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J393t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
