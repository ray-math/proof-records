import ProofLab.Erdos1011N41S10A5L9R223J85T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R223J85t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 223 85 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R223J85t3_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 1), (13, true, 5), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 6), (22, true, 1), (23, true, 5), (24, true, 7), (25, true, 1), (26, true, 2), (27, true, 2), (28, true, 1), (29, true, 4), (30, true, 7), (31, true, 4), (32, true, 7), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R223J85t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
