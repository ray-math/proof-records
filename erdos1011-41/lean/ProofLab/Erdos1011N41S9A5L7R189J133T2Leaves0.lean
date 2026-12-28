import ProofLab.Erdos1011N41S9A5L7R189J133T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R189J133t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 189 133 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 189 133 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R189J133t2_sparse0)
    (cert := [(0, true, 24), (1, true, 19), (2, true, 24), (3, true, 5), (4, true, 5), (5, true, 24), (6, true, 19), (7, true, 24), (8, true, 24), (9, true, 24), (10, true, 8), (11, true, 19), (12, true, 19), (13, true, 19), (14, true, 19), (15, true, 19), (16, true, 5), (17, true, 14), (18, true, 24), (19, true, 5), (20, true, 17), (21, true, 5), (22, true, 9), (23, true, 10), (24, true, 24), (25, true, 7), (26, true, 15), (27, true, 5), (28, true, 19), (29, true, 13), (30, true, 24), (31, true, 8), (32, true, 5), (33, true, 11), (34, true, 16), (35, true, 3), (36, true, 13), (37, true, 24), (38, true, 24), (39, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R189J133t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
