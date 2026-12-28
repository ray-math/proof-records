import ProofLab.Erdos1011N41S8L5R61J37T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t7_sparse0)
    (cert := [(0, true, 6), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 28), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 8), (9, true, 4), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 4), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 8), (22, true, 2), (23, true, 6), (24, true, 8), (25, true, 8), (26, true, 6), (27, true, 1), (28, true, 17), (29, true, 2), (30, true, 8), (31, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
