import ProofLab.Erdos1011N41S10A5L7R189J133T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R189J133t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 189 133 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 189 133 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R189J133t3_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 8), (10, true, 10), (11, true, 10), (12, true, 2), (13, true, 24), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 4), (18, true, 10), (19, true, 10), (20, true, 6), (21, true, 2), (22, true, 6), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 4), (27, true, 10), (28, true, 4), (29, true, 10), (30, true, 10), (31, true, 6), (32, true, 8), (33, true, 10), (34, true, 10), (35, true, 17), (36, true, 10), (37, true, 10), (38, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R189J133t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
