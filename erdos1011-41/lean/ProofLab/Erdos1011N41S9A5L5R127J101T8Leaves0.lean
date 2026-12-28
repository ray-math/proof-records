import ProofLab.Erdos1011N41S9A5L5R127J101T8Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t8_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 8 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 8 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t8_sparse0)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 1), (3, true, 2), (4, true, 1), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 3), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 3), (20, true, 1), (21, true, 2), (22, true, 2), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 1), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 1), (31, true, 2), (32, true, 3), (33, true, 1), (34, true, 3), (35, true, 1), (36, true, 3), (37, true, 1), (38, true, 1), (39, true, 3), (40, true, 1), (41, true, 1), (42, true, 3), (43, true, 3), (44, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
