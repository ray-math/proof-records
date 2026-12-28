import ProofLab.Erdos1011N41S10A6L5StarR239J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t4_sparse0)
    (cert := [(0, true, 36), (1, true, 72), (2, true, 36), (3, true, 36), (4, true, 36), (5, true, 72), (6, true, 72), (7, true, 72), (8, true, 36), (9, true, 36), (10, true, 72), (11, true, 72), (12, true, 3), (13, true, 69), (14, true, 69), (15, true, 3), (16, true, 69), (17, true, 72), (18, true, 6), (19, true, 6), (20, true, 72), (21, true, 32), (22, true, 40), (23, true, 6), (24, true, 6), (25, true, 72), (26, true, 72), (27, true, 72), (28, true, 48), (29, true, 8), (30, true, 8), (31, true, 80), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 60), (39, true, 18), (40, true, 3), (41, true, 3), (42, true, 48), (43, true, 30), (44, true, 8), (45, true, 64), (46, true, 80), (47, true, 40), (48, true, 8), (49, true, 16), (50, true, 8), (51, true, 80), (52, true, 3), (53, true, 33), (54, true, 72), (55, true, 72), (56, true, 72), (57, true, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
