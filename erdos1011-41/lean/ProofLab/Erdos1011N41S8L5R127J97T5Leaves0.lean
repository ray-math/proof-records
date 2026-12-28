import ProofLab.Erdos1011N41S8L5R127J97T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J97t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 97 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 97 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J97t5_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 2), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 3), (14, true, 3), (15, true, 1), (16, true, 4), (17, true, 4), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4)])
    (bcert := [(230, false, 1), (232, false, 1), (236, false, 1), (244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J97t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
