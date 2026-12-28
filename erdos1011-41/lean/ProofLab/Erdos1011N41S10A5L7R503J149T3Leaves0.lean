import ProofLab.Erdos1011N41S10A5L7R503J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t3_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 30), (16, true, 14), (17, true, 14), (18, true, 12), (19, true, 14), (20, true, 12), (21, true, 14), (22, true, 4), (23, true, 4), (24, true, 20), (25, true, 20), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 20), (31, true, 20), (32, true, 10), (33, true, 10), (34, true, 20), (35, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
