import ProofLab.Erdos1011N41S9A5L5R111J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R111J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R111J101t3_sparse0)
    (cert := [(0, true, 55), (1, true, 55), (2, true, 55), (3, true, 55), (4, true, 55), (5, true, 55), (6, true, 55), (7, true, 55), (8, true, 88), (9, true, 22), (10, true, 40), (11, true, 40), (12, true, 11), (13, true, 99), (14, true, 40), (15, true, 40), (16, true, 11), (17, true, 99), (18, true, 55), (19, true, 55), (20, true, 44), (21, true, 88), (22, true, 77), (23, true, 99), (24, true, 15), (25, true, 25), (26, true, 40), (27, true, 40), (28, true, 25), (29, true, 15), (30, true, 15), (31, true, 15), (32, true, 10), (33, true, 5), (34, true, 15), (35, true, 20), (36, true, 5), (37, true, 35), (38, true, 20), (39, true, 35), (40, true, 55), (41, true, 55), (42, true, 55), (43, true, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R111J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
