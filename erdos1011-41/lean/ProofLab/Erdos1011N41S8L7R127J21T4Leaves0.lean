import ProofLab.Erdos1011N41S8L7R127J21T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t4_sparse0)
    (cert := [(0, true, 25), (1, true, 25), (2, true, 1), (3, true, 14), (4, true, 11), (5, true, 15), (6, true, 14), (7, true, 25), (8, true, 25), (9, true, 41), (10, true, 15), (11, true, 15), (12, true, 9), (13, true, 1), (14, true, 16), (15, true, 16), (16, true, 24), (17, true, 15), (18, true, 9), (19, true, 9), (20, true, 3), (21, true, 6), (22, true, 6), (23, true, 3), (24, true, 24), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 28), (30, true, 15), (31, true, 15), (32, true, 1), (33, true, 9)])
    (bcert := [(230, false, 13), (236, false, 13), (260, false, 13), (292, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
