import ProofLab.Erdos1011N41S10A4L7R503J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R503J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 503 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 503 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R503J149t2_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 4), (14, true, 2), (15, true, 6), (16, true, 16), (17, true, 4), (18, true, 10), (19, true, 10), (20, true, 4), (21, true, 10), (22, true, 10), (23, true, 1), (24, true, 5), (25, true, 11), (26, true, 5), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 10), (32, true, 10), (33, true, 4), (34, true, 6), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R503J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
