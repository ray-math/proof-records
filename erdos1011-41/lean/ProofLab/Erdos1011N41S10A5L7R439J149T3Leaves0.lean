import ProofLab.Erdos1011N41S10A5L7R439J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R439J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 439 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 439 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R439J149t3_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 6), (4, true, 6), (5, true, 3), (6, true, 3), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 3), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 12), (17, true, 2), (18, true, 10), (19, true, 12), (20, true, 6), (21, true, 6), (22, true, 12), (23, true, 2), (24, true, 2), (25, true, 14), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 12), (32, true, 4), (33, true, 8), (34, true, 2), (35, true, 8), (36, true, 14), (37, true, 8), (38, true, 14), (39, true, 6), (40, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R439J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
