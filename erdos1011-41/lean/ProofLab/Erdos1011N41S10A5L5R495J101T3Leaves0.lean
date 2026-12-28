import ProofLab.Erdos1011N41S10A5L5R495J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R495J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R495J101t3_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 12), (10, true, 14), (11, true, 14), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 8), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 12), (23, true, 12), (24, true, 14), (25, true, 8), (26, true, 2), (27, true, 14), (28, true, 6), (29, true, 2), (30, true, 6), (31, true, 6), (32, true, 12), (33, true, 4), (34, true, 2), (35, true, 8), (36, true, 4), (37, true, 12), (38, true, 4), (39, true, 4), (40, true, 2), (41, true, 2), (42, true, 9), (43, true, 14), (44, true, 14), (45, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
