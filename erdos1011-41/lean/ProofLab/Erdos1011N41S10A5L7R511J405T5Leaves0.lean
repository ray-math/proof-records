import ProofLab.Erdos1011N41S10A5L7R511J405T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t5_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 6), (18, true, 4), (19, true, 8), (20, true, 2), (21, true, 4), (22, true, 4), (23, true, 2), (24, true, 10), (25, true, 10), (26, true, 4), (27, true, 2), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 5), (38, true, 10), (39, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
