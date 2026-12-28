import ProofLab.Erdos1011N41S10A6L5StarR127J101T10Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t10_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 10 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 10 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t10_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 3), (15, true, 1), (16, true, 2), (17, true, 2), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 3), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 3), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 3), (31, true, 1), (32, true, 1), (33, true, 3), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 3), (40, true, 1), (41, true, 1), (42, true, 3), (43, true, 3), (44, true, 1), (45, true, 3), (46, true, 1), (47, true, 2), (48, true, 3), (49, true, 3), (50, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t10_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
