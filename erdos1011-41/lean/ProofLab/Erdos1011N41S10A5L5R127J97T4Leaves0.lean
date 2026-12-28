import ProofLab.Erdos1011N41S10A5L5R127J97T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J97t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 97 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J97t4_sparse0)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 8), (9, true, 9), (10, true, 9), (11, true, 9), (12, true, 9), (13, true, 8), (14, true, 16), (15, true, 9), (16, true, 9), (17, true, 9), (18, true, 9), (19, true, 16), (20, true, 8), (21, true, 2), (22, true, 7), (23, true, 9), (24, true, 2), (25, true, 7), (26, true, 2), (27, true, 7), (28, true, 8), (29, true, 16), (30, true, 16), (31, true, 5), (32, true, 12), (33, true, 7), (34, true, 7), (35, true, 16), (36, true, 3), (37, true, 7), (38, true, 14), (39, true, 4), (40, true, 7), (41, true, 1), (42, true, 16), (43, true, 5), (44, true, 12), (45, true, 8), (46, true, 16), (47, true, 8), (48, true, 16), (49, true, 16), (50, true, 8), (51, true, 9), (52, true, 3), (53, true, 16), (54, true, 16), (55, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J97t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
