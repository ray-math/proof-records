import ProofLab.Erdos1011N41S9A4L5R253J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t4_sparse0)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 1), (3, true, 2), (4, true, 1), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 2), (32, true, 2), (33, true, 1), (34, true, 2), (35, true, 1)])
    (bcert := [(486, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
