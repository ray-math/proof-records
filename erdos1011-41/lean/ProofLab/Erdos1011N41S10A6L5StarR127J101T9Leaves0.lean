import ProofLab.Erdos1011N41S10A6L5StarR127J101T9Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t9_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 9 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 9 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t9_sparse0)
    (cert := [(0, true, 8), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 7), (9, true, 14), (10, true, 14), (11, true, 10), (12, true, 4), (13, true, 6), (14, true, 10), (15, true, 14), (16, true, 10), (17, true, 10), (18, true, 6), (19, true, 4), (20, true, 7), (21, true, 7), (22, true, 10), (23, true, 8), (24, true, 2), (25, true, 10), (26, true, 14), (27, true, 4), (28, true, 14), (29, true, 6), (30, true, 14), (31, true, 10), (32, true, 4), (33, true, 2), (34, true, 8), (35, true, 4), (36, true, 4), (37, true, 8), (38, true, 6), (39, true, 14), (40, true, 7), (41, true, 7), (42, true, 14), (43, true, 14), (44, true, 3), (45, true, 4), (46, true, 14), (47, true, 14), (48, true, 14), (49, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t9_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
