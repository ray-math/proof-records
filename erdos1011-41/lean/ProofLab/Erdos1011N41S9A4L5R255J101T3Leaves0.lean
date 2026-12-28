import ProofLab.Erdos1011N41S9A4L5R255J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R255J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R255J101t3_sparse0)
    (cert := [(0, true, 14), (1, true, 4), (2, true, 14), (3, true, 10), (4, true, 14), (5, true, 14), (6, true, 4), (7, true, 10), (8, true, 14), (9, true, 14), (10, true, 4), (11, true, 14), (12, true, 12), (13, true, 12), (14, true, 10), (15, true, 12), (16, true, 10), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 12), (22, true, 6), (23, true, 2), (24, true, 2), (25, true, 10), (26, true, 4), (27, true, 4), (28, true, 2), (29, true, 8), (30, true, 2), (31, true, 4), (32, true, 6), (33, true, 5), (34, true, 2), (35, true, 4), (36, true, 4), (37, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R255J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
