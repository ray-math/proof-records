import ProofLab.Erdos1011N41S10A6L5StarR239J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t6_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 6), (6, true, 6), (7, true, 3), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 12), (15, true, 12), (16, true, 2), (17, true, 10), (18, true, 12), (19, true, 12), (20, true, 6), (21, true, 6), (22, true, 8), (23, true, 2), (24, true, 14), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 2), (30, true, 10), (31, true, 14), (32, true, 4), (33, true, 2), (34, true, 4), (35, true, 8), (36, true, 4), (37, true, 14), (38, true, 2), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
