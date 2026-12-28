import ProofLab.Erdos1011N41S8L7R63J21T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R63J21t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R63J21t5_sparse0)
    (cert := [(0, true, 9), (1, true, 6), (2, true, 9), (3, true, 3), (4, true, 6), (5, true, 6), (6, true, 1), (7, true, 4), (8, true, 3), (9, true, 5), (10, true, 4), (11, true, 5), (12, true, 6), (13, true, 4), (14, true, 5), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 4), (20, true, 5), (21, true, 6), (22, true, 9), (23, true, 3), (24, true, 3), (25, true, 9), (26, true, 1), (27, true, 3), (28, true, 6), (29, true, 1), (30, true, 5), (31, true, 9), (32, true, 6), (33, true, 3)])
    (bcert := [(172, false, 5), (230, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R63J21t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
