import ProofLab.Erdos1011N41S9A4L5R255J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R255J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R255J101t4_sparse0)
    (cert := [(0, true, 5), (1, true, 6), (2, true, 5), (3, true, 1), (4, true, 6), (5, true, 1), (6, true, 6), (7, true, 2), (8, true, 4), (9, true, 6), (10, true, 6), (11, true, 1), (12, true, 2), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 4), (17, true, 6), (18, true, 4), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 4), (25, true, 4), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 1), (34, true, 1), (35, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R255J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
