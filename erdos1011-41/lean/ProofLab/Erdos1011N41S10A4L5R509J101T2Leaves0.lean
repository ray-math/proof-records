import ProofLab.Erdos1011N41S10A4L5R509J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R509J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 509 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 509 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R509J101t2_sparse0)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 6), (14, true, 16), (15, true, 4), (16, true, 10), (17, true, 10), (18, true, 1), (19, true, 5), (20, true, 11), (21, true, 5), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 4), (32, true, 6), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R509J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
