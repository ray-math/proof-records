import ProofLab.Erdos1011N41S10A4L7R509J389T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R509J389t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 509 389 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 509 389 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R509J389t2_sparse0)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 1), (3, true, 4), (4, true, 2), (5, true, 1), (6, true, 3), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 4), (22, true, 1), (23, true, 2), (24, true, 3), (25, true, 1), (26, true, 3), (27, true, 2), (28, true, 1), (29, true, 4), (30, true, 1), (31, true, 2), (32, true, 1), (33, true, 3), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 1), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 1), (44, true, 1), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R509J389t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
