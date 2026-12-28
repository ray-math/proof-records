import ProofLab.Erdos1011N41S9A4L7R127J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R127J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 127 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 127 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R127J21t2_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 20), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 20), (9, true, 5), (10, true, 15), (11, true, 35), (12, true, 5), (13, true, 1), (14, true, 5), (15, true, 1), (16, true, 20), (17, true, 20), (18, true, 1), (19, true, 5), (20, true, 20), (21, true, 20), (22, true, 4), (23, true, 2), (24, true, 2), (25, true, 4), (26, true, 20), (27, true, 20), (28, true, 5), (29, true, 5), (30, true, 20), (31, true, 6), (32, true, 14), (33, true, 5), (34, true, 5)])
    (bcert := [(548, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
