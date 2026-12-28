import ProofLab.Erdos1011N41S8L5R111J37T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t5_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 1), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 1), (8, true, 3), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 3), (13, true, 1), (14, true, 2), (15, true, 3), (16, true, 1), (17, true, 2), (18, true, 2), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2)])
    (bcert := [(118, false, 2), (180, false, 2), (292, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
