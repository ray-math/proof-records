import ProofLab.Erdos1011N41S9A4L5R125J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J101t4_sparse0)
    (cert := [(0, true, 144), (1, true, 144), (2, true, 144), (3, true, 144), (4, true, 144), (5, true, 80), (6, true, 108), (7, true, 108), (8, true, 80), (9, true, 16), (10, true, 64), (11, true, 80), (12, true, 80), (13, true, 80), (14, true, 72), (15, true, 36), (16, true, 72), (17, true, 36), (18, true, 64), (19, true, 16), (20, true, 80), (21, true, 80), (22, true, 64), (23, true, 16), (24, true, 16), (25, true, 64), (26, true, 64), (27, true, 16), (28, true, 108), (29, true, 144), (30, true, 72), (31, true, 36), (32, true, 108), (33, true, 72), (34, true, 36), (35, true, 144), (36, true, 80), (37, true, 80), (38, true, 16), (39, true, 64), (40, true, 48), (41, true, 32), (42, true, 64), (43, true, 16), (44, true, 80), (45, true, 80), (46, true, 31), (47, true, 23), (48, true, 18), (49, true, 144), (50, true, 64), (51, true, 144), (52, true, 144), (53, true, 144), (54, true, 144)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
