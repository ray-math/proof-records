import ProofLab.Erdos1011N41S10A5L5R511J229T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t6_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 9), (10, true, 9), (11, true, 9), (12, true, 18), (13, true, 16), (14, true, 16), (15, true, 12), (16, true, 2), (17, true, 16), (18, true, 10), (19, true, 2), (20, true, 2), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 16), (27, true, 14), (28, true, 14), (29, true, 6), (30, true, 2), (31, true, 4), (32, true, 2), (33, true, 14), (34, true, 8), (35, true, 2), (36, true, 4), (37, true, 7), (38, true, 2), (39, true, 18), (40, true, 18), (41, true, 9), (42, true, 9), (43, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
