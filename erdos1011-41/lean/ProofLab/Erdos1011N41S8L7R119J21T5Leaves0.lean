import ProofLab.Erdos1011N41S8L7R119J21T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t5_sparse0)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 6), (6, true, 10), (7, true, 2), (8, true, 6), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 6), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 6), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 6), (22, true, 7), (23, true, 4), (24, true, 4), (25, true, 2)])
    (bcert := [(268, false, 4), (300, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
