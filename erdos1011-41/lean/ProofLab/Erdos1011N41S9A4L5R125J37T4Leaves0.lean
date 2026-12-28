import ProofLab.Erdos1011N41S9A4L5R125J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J37t4_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 14), (9, true, 6), (10, true, 1), (11, true, 5), (12, true, 2), (13, true, 5), (14, true, 2), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 2), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 2), (23, true, 1), (24, true, 6), (25, true, 6), (26, true, 1), (27, true, 2), (28, true, 5), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 2), (33, true, 7), (34, true, 3), (35, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
