import ProofLab.Erdos1011N41S9A4L7R119J21T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t4_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 14), (8, true, 6), (9, true, 1), (10, true, 6), (11, true, 1), (12, true, 5), (13, true, 2), (14, true, 6), (15, true, 1), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 2), (20, true, 5), (21, true, 2), (22, true, 4), (23, true, 3), (24, true, 4), (25, true, 6), (26, true, 6), (27, true, 4), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 2), (32, true, 7), (33, true, 3), (34, true, 6), (35, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
