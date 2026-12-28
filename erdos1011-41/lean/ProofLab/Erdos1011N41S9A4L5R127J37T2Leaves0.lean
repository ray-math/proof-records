import ProofLab.Erdos1011N41S9A4L5R127J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J37t2_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 10), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 15), (11, true, 4), (12, true, 2), (13, true, 5), (14, true, 1), (15, true, 10), (16, true, 10), (17, true, 2), (18, true, 4), (19, true, 10), (20, true, 10), (21, true, 5), (22, true, 5), (23, true, 10), (24, true, 1), (25, true, 5), (26, true, 1), (27, true, 5), (28, true, 10), (29, true, 10), (30, true, 6), (31, true, 4), (32, true, 5), (33, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
