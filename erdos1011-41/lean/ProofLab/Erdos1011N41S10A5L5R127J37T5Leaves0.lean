import ProofLab.Erdos1011N41S10A5L5R127J37T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t5_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 22), (9, true, 4), (10, true, 8), (11, true, 8), (12, true, 4), (13, true, 8), (14, true, 4), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 6), (19, true, 4), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 6), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 6), (29, true, 8), (30, true, 4), (31, true, 4), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 12), (40, true, 3), (41, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
