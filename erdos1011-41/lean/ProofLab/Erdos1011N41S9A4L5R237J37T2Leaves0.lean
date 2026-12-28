import ProofLab.Erdos1011N41S9A4L5R237J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R237J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 237 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 237 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R237J37t2_sparse0)
    (cert := [(0, true, 27), (1, true, 11), (2, true, 11), (3, true, 16), (4, true, 27), (5, true, 27), (6, true, 27), (7, true, 27), (8, true, 27), (9, true, 16), (10, true, 5), (11, true, 9), (12, true, 5), (13, true, 22), (14, true, 27), (15, true, 27), (16, true, 27), (17, true, 9), (18, true, 27), (19, true, 9), (20, true, 27), (21, true, 9), (22, true, 27), (23, true, 27), (24, true, 32), (25, true, 5), (26, true, 10), (27, true, 11), (28, true, 5), (29, true, 27), (30, true, 5), (31, true, 21), (32, true, 1), (33, true, 32), (34, true, 31), (35, true, 9), (36, true, 9), (37, true, 5), (38, true, 27), (39, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R237J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
