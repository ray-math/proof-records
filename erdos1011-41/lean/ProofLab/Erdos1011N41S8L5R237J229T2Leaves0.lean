import ProofLab.Erdos1011N41S8L5R237J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R237J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 229 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 237 229 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R237J229t2_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 14), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 6), (7, true, 8), (8, true, 6), (9, true, 8), (10, true, 8), (11, true, 4), (12, true, 8), (13, true, 2), (14, true, 8), (15, true, 8), (16, true, 4), (17, true, 2), (18, true, 8), (19, true, 6), (20, true, 8), (21, true, 11), (22, true, 8), (23, true, 2), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8)])
    (bcert := [(108, false, 22), (110, false, 36)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R237J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
