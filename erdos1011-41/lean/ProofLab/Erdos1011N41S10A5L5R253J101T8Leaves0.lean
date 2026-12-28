import ProofLab.Erdos1011N41S10A5L5R253J101T8Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t8_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 8 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 8 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t8_sparse0)
    (cert := [(0, true, 3), (1, true, 2), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 1), (20, true, 3), (21, true, 2), (22, true, 2), (23, true, 3), (24, true, 2), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 3), (29, true, 3), (30, true, 1), (31, true, 3), (32, true, 2), (33, true, 2), (34, true, 1), (35, true, 3), (36, true, 3), (37, true, 1), (38, true, 1), (39, true, 3), (40, true, 2), (41, true, 2), (42, true, 3), (43, true, 1), (44, true, 2), (45, true, 1), (46, true, 3), (47, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
