import ProofLab.Erdos1011N41S9A5L5R125J101T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t7_sparse0)
    (cert := [(0, true, 14), (1, true, 21), (2, true, 5), (3, true, 21), (4, true, 21), (5, true, 21), (6, true, 7), (7, true, 16), (8, true, 16), (9, true, 7), (10, true, 21), (11, true, 16), (12, true, 16), (13, true, 21), (14, true, 7), (15, true, 16), (16, true, 5), (17, true, 21), (18, true, 5), (19, true, 5), (20, true, 8), (21, true, 3), (22, true, 13), (23, true, 21), (24, true, 21), (25, true, 2), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 7), (31, true, 21), (32, true, 7), (33, true, 21), (34, true, 21), (35, true, 7), (36, true, 8), (37, true, 6), (38, true, 7), (39, true, 21), (40, true, 21), (41, true, 21), (42, true, 21), (43, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
