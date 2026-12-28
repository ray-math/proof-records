import ProofLab.Erdos1011N41S10A5L7R445J389T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R445J389t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 445 389 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 445 389 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R445J389t4_sparse0)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 15), (3, true, 15), (4, true, 15), (5, true, 15), (6, true, 15), (7, true, 15), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 30), (12, true, 12), (13, true, 18), (14, true, 20), (15, true, 10), (16, true, 30), (17, true, 15), (18, true, 15), (19, true, 20), (20, true, 10), (21, true, 5), (22, true, 17), (23, true, 48), (24, true, 30), (25, true, 28), (26, true, 1), (27, true, 31), (28, true, 43), (29, true, 13), (30, true, 15), (31, true, 15), (32, true, 15), (33, true, 15), (34, true, 15), (35, true, 15), (36, true, 15), (37, true, 15), (38, true, 15), (39, true, 15), (40, true, 15), (41, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R445J389t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
