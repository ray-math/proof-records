import ProofLab.Erdos1011N41S8L5R253J229T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R253J229t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 229 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 253 229 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R253J229t5_sparse0)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 6), (3, true, 4), (4, true, 4), (5, true, 2), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 2), (11, true, 4), (12, true, 2), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 2), (17, true, 2), (18, true, 4), (19, true, 4), (20, true, 5), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4)])
    (bcert := [(108, false, 10), (110, false, 16), (116, false, 10), (118, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R253J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
