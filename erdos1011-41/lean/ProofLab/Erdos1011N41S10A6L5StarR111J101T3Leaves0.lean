import ProofLab.Erdos1011N41S10A6L5StarR111J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R111J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R111J101t3_sparse0)
    (cert := [(0, true, 24), (1, true, 12), (2, true, 8), (3, true, 16), (4, true, 36), (5, true, 36), (6, true, 36), (7, true, 36), (8, true, 4), (9, true, 20), (10, true, 36), (11, true, 36), (12, true, 24), (13, true, 29), (14, true, 36), (15, true, 36), (16, true, 24), (17, true, 36), (18, true, 14), (19, true, 14), (20, true, 36), (21, true, 24), (22, true, 14), (23, true, 8), (24, true, 6), (25, true, 24), (26, true, 36), (27, true, 14), (28, true, 14), (29, true, 12), (30, true, 36), (31, true, 12), (32, true, 36), (33, true, 24), (34, true, 12), (35, true, 36), (36, true, 36), (37, true, 12), (38, true, 24), (39, true, 8), (40, true, 6), (41, true, 4), (42, true, 10), (43, true, 14), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 7), (48, true, 7), (49, true, 7), (50, true, 23), (51, true, 36), (52, true, 36), (53, true, 36), (54, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R111J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
