import ProofLab.Erdos1011N41S10A5L7R509J389T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R509J389t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 509 389 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 509 389 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R509J389t2_sparse0)
    (cert := [(0, true, 20), (1, true, 15), (2, true, 5), (3, true, 8), (4, true, 5), (5, true, 15), (6, true, 20), (7, true, 20), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 12), (22, true, 5), (23, true, 20), (24, true, 5), (25, true, 5), (26, true, 10), (27, true, 15), (28, true, 5), (29, true, 10), (30, true, 15), (31, true, 10), (32, true, 5), (33, true, 15), (34, true, 10), (35, true, 10), (36, true, 5), (37, true, 5), (38, true, 12), (39, true, 12), (40, true, 8), (41, true, 4), (42, true, 12), (43, true, 8), (44, true, 4), (45, true, 12), (46, true, 20), (47, true, 5), (48, true, 2), (49, true, 3), (50, true, 20), (51, true, 12), (52, true, 20), (53, true, 8), (54, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R509J389t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
