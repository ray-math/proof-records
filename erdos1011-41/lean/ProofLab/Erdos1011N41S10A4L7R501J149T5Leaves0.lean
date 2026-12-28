import ProofLab.Erdos1011N41S10A4L7R501J149T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R501J149t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 501 149 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R501J149t5_sparse0)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 45), (3, true, 15), (4, true, 15), (5, true, 15), (6, true, 45), (7, true, 15), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 15), (12, true, 30), (13, true, 7), (14, true, 22), (15, true, 15), (16, true, 7), (17, true, 15), (18, true, 22), (19, true, 15), (20, true, 22), (21, true, 18), (22, true, 4), (23, true, 23), (24, true, 2), (25, true, 19), (26, true, 7), (27, true, 15), (28, true, 22), (29, true, 36), (30, true, 8), (31, true, 15), (32, true, 15), (33, true, 15), (34, true, 15), (35, true, 15), (36, true, 15), (37, true, 22), (38, true, 5), (39, true, 17), (40, true, 8), (41, true, 8), (42, true, 28), (43, true, 4), (44, true, 7), (45, true, 15), (46, true, 15), (47, true, 15), (48, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R501J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
