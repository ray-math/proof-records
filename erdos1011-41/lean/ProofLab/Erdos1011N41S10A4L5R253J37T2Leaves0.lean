import ProofLab.Erdos1011N41S10A4L5R253J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J37t2_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 8), (3, true, 8), (4, true, 4), (5, true, 4), (6, true, 8), (7, true, 8), (8, true, 12), (9, true, 4), (10, true, 4), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 4), (16, true, 28), (17, true, 2), (18, true, 12), (19, true, 2), (20, true, 12), (21, true, 10), (22, true, 4), (23, true, 12), (24, true, 12), (25, true, 16), (26, true, 12), (27, true, 4), (28, true, 12), (29, true, 12), (30, true, 8), (31, true, 6), (32, true, 12), (33, true, 2), (34, true, 10), (35, true, 4), (36, true, 12), (37, true, 12), (38, true, 16), (39, true, 12), (40, true, 16), (41, true, 12), (42, true, 7), (43, true, 13), (44, true, 12), (45, true, 12), (46, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
