import ProofLab.Erdos1011N41S9A5L5R125J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J37t4_sparse0)
    (cert := [(0, true, 3), (1, true, 6), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 6), (6, true, 3), (7, true, 6), (8, true, 3), (9, true, 3), (10, true, 30), (11, true, 6), (12, true, 8), (13, true, 10), (14, true, 6), (15, true, 6), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 10), (27, true, 2), (28, true, 10), (29, true, 10), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 18), (34, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
