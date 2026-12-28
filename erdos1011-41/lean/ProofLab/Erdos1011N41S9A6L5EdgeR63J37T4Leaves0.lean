import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t4_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 15), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 3), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 1), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 5), (24, true, 4), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 9), (32, true, 3), (33, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
