import ProofLab.Erdos1011N41S10A5L5R125J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 101 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J101t4_sparse0)
    (cert := [(0, true, 52), (1, true, 52), (2, true, 52), (3, true, 52), (4, true, 52), (5, true, 286), (6, true, 28), (7, true, 28), (8, true, 8), (9, true, 20), (10, true, 28), (11, true, 4), (12, true, 24), (13, true, 28), (14, true, 12), (15, true, 16), (16, true, 4), (17, true, 24), (18, true, 28), (19, true, 24), (20, true, 4), (21, true, 8), (22, true, 20), (23, true, 4), (24, true, 24), (25, true, 28), (26, true, 28), (27, true, 24), (28, true, 4), (29, true, 24), (30, true, 4), (31, true, 28), (32, true, 28), (33, true, 16), (34, true, 12), (35, true, 52), (36, true, 52), (37, true, 52), (38, true, 52), (39, true, 52), (40, true, 52), (41, true, 26), (42, true, 52), (43, true, 52), (44, true, 52), (45, true, 52), (46, true, 52), (47, true, 52), (48, true, 26), (49, true, 24), (50, true, 4), (51, true, 20), (52, true, 8), (53, true, 28), (54, true, 8), (55, true, 20), (56, true, 28), (57, true, 28), (58, true, 28), (59, true, 14), (60, true, 155), (61, true, 52), (62, true, 52), (63, true, 52), (64, true, 52), (65, true, 52), (66, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
