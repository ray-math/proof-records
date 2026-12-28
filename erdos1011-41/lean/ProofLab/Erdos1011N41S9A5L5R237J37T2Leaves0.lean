import ProofLab.Erdos1011N41S9A5L5R237J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R237J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 237 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 237 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R237J37t2_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 1), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 4), (16, true, 1), (17, true, 4), (18, true, 1), (19, true, 3), (20, true, 2), (21, true, 3), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 4), (26, true, 1), (27, true, 1), (28, true, 3), (29, true, 1), (30, true, 2), (31, true, 3), (32, true, 1), (33, true, 4), (34, true, 4), (35, true, 2), (36, true, 1), (37, true, 4), (38, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R237J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
