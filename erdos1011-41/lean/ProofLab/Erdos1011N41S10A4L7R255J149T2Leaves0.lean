import ProofLab.Erdos1011N41S10A4L7R255J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R255J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 255 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 255 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R255J149t2_sparse0)
    (cert := [(0, true, 7), (1, true, 3), (2, true, 7), (3, true, 28), (4, true, 7), (5, true, 4), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 7), (10, true, 3), (11, true, 28), (12, true, 4), (13, true, 7), (14, true, 7), (15, true, 21), (16, true, 49), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 1), (23, true, 3), (24, true, 3), (25, true, 1), (26, true, 4), (27, true, 4), (28, true, 28), (29, true, 28), (30, true, 3), (31, true, 1), (32, true, 28), (33, true, 28), (34, true, 4), (35, true, 4), (36, true, 28), (37, true, 28), (38, true, 7), (39, true, 14), (40, true, 14), (41, true, 35), (42, true, 3), (43, true, 1), (44, true, 2), (45, true, 2), (46, true, 3), (47, true, 1), (48, true, 4), (49, true, 24), (50, true, 7), (51, true, 3), (52, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
