import ProofLab.Erdos1011N41S9A5L5R61J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R61J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 61 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 61 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R61J37t2_sparse0)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 28), (4, true, 28), (5, true, 154), (6, true, 16), (7, true, 8), (8, true, 16), (9, true, 28), (10, true, 12), (11, true, 24), (12, true, 16), (13, true, 28), (14, true, 12), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 28), (19, true, 28), (20, true, 14), (21, true, 28), (22, true, 28), (23, true, 28), (24, true, 28), (25, true, 28), (26, true, 28), (27, true, 28), (28, true, 14), (29, true, 28), (30, true, 12), (31, true, 28), (32, true, 12), (33, true, 20), (34, true, 4), (35, true, 16), (36, true, 40), (37, true, 51), (38, true, 28), (39, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R61J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
