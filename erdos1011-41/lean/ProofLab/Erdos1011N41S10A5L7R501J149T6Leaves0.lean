import ProofLab.Erdos1011N41S10A5L7R501J149T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t6_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 2), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 2), (11, true, 1), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 2), (17, true, 1), (18, true, 6), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
