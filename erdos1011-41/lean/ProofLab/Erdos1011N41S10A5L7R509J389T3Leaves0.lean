import ProofLab.Erdos1011N41S10A5L7R509J389T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R509J389t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 509 389 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 509 389 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R509J389t3_sparse0)
    (cert := [(0, true, 40), (1, true, 26), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 40), (13, true, 50), (14, true, 14), (15, true, 40), (16, true, 10), (17, true, 40), (18, true, 40), (19, true, 10), (20, true, 40), (21, true, 40), (22, true, 10), (23, true, 40), (24, true, 40), (25, true, 10), (26, true, 40), (27, true, 14), (28, true, 2), (29, true, 12), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 24), (34, true, 40), (35, true, 40), (36, true, 14), (37, true, 31), (38, true, 40), (39, true, 14), (40, true, 40), (41, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R509J389t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
