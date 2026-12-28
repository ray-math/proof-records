import ProofLab.Erdos1011N41S10A6L5StarR253J101T8Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t8_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 8 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 8 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t8_sparse0)
    (cert := [(0, true, 5), (1, true, 7), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 7), (6, true, 7), (7, true, 7), (8, true, 21), (9, true, 7), (10, true, 3), (11, true, 4), (12, true, 2), (13, true, 2), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 7), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 7), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 7), (28, true, 1), (29, true, 7), (30, true, 5), (31, true, 3), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 2), (38, true, 12), (39, true, 2), (40, true, 7), (41, true, 7), (42, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
