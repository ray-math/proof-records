import ProofLab.Erdos1011N41S10A5L5R239J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 37 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 37 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J37t3_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 9), (8, true, 9), (9, true, 5), (10, true, 9), (11, true, 9), (12, true, 9), (13, true, 11), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 9), (26, true, 9), (27, true, 9), (28, true, 2), (29, true, 4), (30, true, 9), (31, true, 7), (32, true, 4), (33, true, 9), (34, true, 1), (35, true, 9), (36, true, 5), (37, true, 4), (38, true, 9), (39, true, 1), (40, true, 9), (41, true, 5), (42, true, 4), (43, true, 6), (44, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
