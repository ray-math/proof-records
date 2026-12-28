import ProofLab.Erdos1011N41S9A5L5R253J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t5_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 24), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 3), (14, true, 7), (15, true, 25), (16, true, 7), (17, true, 4), (18, true, 18), (19, true, 18), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 4), (25, true, 18), (26, true, 18), (27, true, 8), (28, true, 14), (29, true, 22), (30, true, 4), (31, true, 12), (32, true, 8), (33, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
