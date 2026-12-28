import ProofLab.Erdos1011N41S10A4L5R253J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t5_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 6), (4, true, 6), (5, true, 4), (6, true, 2), (7, true, 6), (8, true, 2), (9, true, 4), (10, true, 6), (11, true, 6), (12, true, 5), (13, true, 1), (14, true, 5), (15, true, 7), (16, true, 3), (17, true, 3), (18, true, 5), (19, true, 2), (20, true, 5), (21, true, 2), (22, true, 4), (23, true, 10), (24, true, 2), (25, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
