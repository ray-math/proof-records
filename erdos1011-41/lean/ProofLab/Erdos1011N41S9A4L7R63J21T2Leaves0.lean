import ProofLab.Erdos1011N41S9A4L7R63J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R63J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 63 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 63 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R63J21t2_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 11), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 9), (8, true, 11), (9, true, 9), (10, true, 6), (11, true, 18), (12, true, 10), (13, true, 8), (14, true, 3), (15, true, 3), (16, true, 6), (17, true, 2), (18, true, 16), (19, true, 14), (20, true, 4), (21, true, 3), (22, true, 3), (23, true, 4), (24, true, 14), (25, true, 3), (26, true, 3), (27, true, 12), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 9), (32, true, 9), (33, true, 20), (34, true, 16), (35, true, 6), (36, true, 10), (37, true, 20), (38, true, 6), (39, true, 6), (40, true, 3), (41, true, 6), (42, true, 9), (43, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R63J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
