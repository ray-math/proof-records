import ProofLab.Erdos1011N41S10A6L5StarR125J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t5_sparse0)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 22), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 2), (7, true, 23), (8, true, 6), (9, true, 4), (10, true, 20), (11, true, 4), (12, true, 22), (13, true, 4), (14, true, 22), (15, true, 12), (16, true, 14), (17, true, 24), (18, true, 2), (19, true, 24), (20, true, 2), (21, true, 24), (22, true, 1), (23, true, 1), (24, true, 24), (25, true, 2), (26, true, 2), (27, true, 24), (28, true, 10), (29, true, 16), (30, true, 2), (31, true, 24), (32, true, 20), (33, true, 20), (34, true, 12), (35, true, 24), (36, true, 2), (37, true, 20), (38, true, 24), (39, true, 8), (40, true, 8), (41, true, 18), (42, true, 22), (43, true, 4), (44, true, 2), (45, true, 24), (46, true, 2), (47, true, 24), (48, true, 12), (49, true, 14), (50, true, 13), (51, true, 24), (52, true, 24), (53, true, 2), (54, true, 24), (55, true, 24), (56, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
