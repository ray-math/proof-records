import ProofLab.Erdos1011N41S10A5L5R493J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R493J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 493 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 493 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R493J101t3_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 3), (12, true, 3), (13, true, 6), (14, true, 12), (15, true, 12), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 2), (25, true, 10), (26, true, 12), (27, true, 2), (28, true, 4), (29, true, 14), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 10), (34, true, 12), (35, true, 6), (36, true, 14), (37, true, 4), (38, true, 8), (39, true, 6), (40, true, 14), (41, true, 6), (42, true, 6), (43, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R493J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
