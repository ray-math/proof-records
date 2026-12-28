import ProofLab.Erdos1011N41S8L5R231J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R231J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 231 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 231 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R231J101t3_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 1), (4, true, 4), (5, true, 3), (6, true, 7), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 2), (12, true, 5), (13, true, 2), (14, true, 5), (15, true, 2), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 1), (21, true, 5), (22, true, 3), (23, true, 3), (24, true, 1), (25, true, 5), (26, true, 6), (27, true, 3), (28, true, 5)])
    (bcert := [(110, false, 1), (118, false, 1), (236, false, 1), (244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R231J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
