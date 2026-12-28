import ProofLab.Erdos1011N41S10A4L5R255J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R255J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 255 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 255 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R255J101t2_sparse0)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 14), (3, true, 28), (4, true, 42), (5, true, 14), (6, true, 28), (7, true, 14), (8, true, 28), (9, true, 28), (10, true, 28), (11, true, 14), (12, true, 28), (13, true, 14), (14, true, 42), (15, true, 112), (16, true, 16), (17, true, 12), (18, true, 4), (19, true, 12), (20, true, 4), (21, true, 16), (22, true, 16), (23, true, 16), (24, true, 12), (25, true, 4), (26, true, 16), (27, true, 12), (28, true, 4), (29, true, 70), (30, true, 70), (31, true, 16), (32, true, 70), (33, true, 70), (34, true, 7), (35, true, 35), (36, true, 35), (37, true, 77), (38, true, 8), (39, true, 8), (40, true, 16), (41, true, 8), (42, true, 8), (43, true, 16), (44, true, 16), (45, true, 70), (46, true, 70), (47, true, 16), (48, true, 54), (49, true, 28), (50, true, 12), (51, true, 28), (52, true, 28), (53, true, 28), (54, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R255J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
