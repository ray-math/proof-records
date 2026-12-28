import ProofLab.Erdos1011N41S9A4L7R215J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R215J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 215 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 215 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R215J21t3_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 7), (3, true, 8), (4, true, 8), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 7), (11, true, 11), (12, true, 9), (13, true, 18), (14, true, 2), (15, true, 16), (16, true, 18), (17, true, 9), (18, true, 9), (19, true, 18), (20, true, 9), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 2), (25, true, 2), (26, true, 20), (27, true, 12), (28, true, 9), (29, true, 9), (30, true, 18), (31, true, 8), (32, true, 10), (33, true, 2), (34, true, 20), (35, true, 4), (36, true, 10), (37, true, 9), (38, true, 9), (39, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R215J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
