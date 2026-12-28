import ProofLab.Erdos1011N41S9A5L5R237J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R237J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 237 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 237 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R237J101t2_sparse0)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 5), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 10), (9, true, 18), (10, true, 2), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 2), (20, true, 18), (21, true, 18), (22, true, 2), (23, true, 8), (24, true, 14), (25, true, 18), (26, true, 16), (27, true, 10), (28, true, 5), (29, true, 5), (30, true, 10), (31, true, 10), (32, true, 5), (33, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R237J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
