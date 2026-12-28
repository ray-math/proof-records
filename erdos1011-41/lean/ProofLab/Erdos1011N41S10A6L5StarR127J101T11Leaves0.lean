import ProofLab.Erdos1011N41S10A6L5StarR127J101T11Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t11_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 11 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 11 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t11_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 7), (6, true, 7), (7, true, 7), (8, true, 5), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 7), (13, true, 5), (14, true, 4), (15, true, 4), (16, true, 1), (17, true, 3), (18, true, 5), (19, true, 7), (20, true, 4), (21, true, 1), (22, true, 3), (23, true, 4), (24, true, 7), (25, true, 5), (26, true, 3), (27, true, 3), (28, true, 7), (29, true, 3), (30, true, 3), (31, true, 2), (32, true, 7), (33, true, 4), (34, true, 6), (35, true, 3), (36, true, 3), (37, true, 4), (38, true, 6), (39, true, 6), (40, true, 2), (41, true, 1), (42, true, 2), (43, true, 7), (44, true, 7), (45, true, 4), (46, true, 1), (47, true, 7), (48, true, 3), (49, true, 2), (50, true, 4), (51, true, 2), (52, true, 7), (53, true, 7), (54, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t11_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
