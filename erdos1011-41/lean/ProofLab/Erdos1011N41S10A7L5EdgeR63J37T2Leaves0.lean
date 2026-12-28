import ProofLab.Erdos1011N41S10A7L5EdgeR63J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 63 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 63 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R63J37t2_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 49), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 7), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 6), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 2), (21, true, 10), (22, true, 4), (23, true, 3), (24, true, 3), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 7), (29, true, 8), (30, true, 10), (31, true, 10), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 28), (41, true, 7), (42, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
