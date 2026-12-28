import ProofLab.Erdos1011N41S9A4L7R189J133T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R189J133t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 189 133 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 189 133 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R189J133t2_sparse0)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 19), (8, true, 5), (9, true, 8), (10, true, 19), (11, true, 19), (12, true, 19), (13, true, 5), (14, true, 14), (15, true, 19), (16, true, 4), (17, true, 15), (18, true, 24), (19, true, 2), (20, true, 1), (21, true, 24), (22, true, 10), (23, true, 9), (24, true, 24), (25, true, 3), (26, true, 24), (27, true, 24), (28, true, 8), (29, true, 24), (30, true, 5), (31, true, 3), (32, true, 16), (33, true, 16), (34, true, 3), (35, true, 13), (36, true, 24), (37, true, 24), (38, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R189J133t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
