import ProofLab.Erdos1011N41S10A4L5R255J225T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R255J225t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 255 225 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 255 225 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R255J225t2_sparse0)
    (cert := [(0, true, 112), (1, true, 42), (2, true, 42), (3, true, 70), (4, true, 70), (5, true, 112), (6, true, 112), (7, true, 112), (8, true, 112), (9, true, 112), (10, true, 112), (11, true, 112), (12, true, 64), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 35), (17, true, 48), (18, true, 16), (19, true, 64), (20, true, 64), (21, true, 48), (22, true, 16), (23, true, 35), (24, true, 35), (25, true, 35), (26, true, 35), (27, true, 32), (28, true, 32), (29, true, 16), (30, true, 48), (31, true, 64), (32, true, 64), (33, true, 70), (34, true, 77), (35, true, 70), (36, true, 77), (37, true, 70), (38, true, 77), (39, true, 7), (40, true, 7), (41, true, 56), (42, true, 77), (43, true, 14), (44, true, 56), (45, true, 70), (46, true, 7), (47, true, 63), (48, true, 48), (49, true, 16), (50, true, 64), (51, true, 16), (52, true, 48), (53, true, 64), (54, true, 32), (55, true, 32), (56, true, 64), (57, true, 8), (58, true, 27), (59, true, 21), (60, true, 48), (61, true, 112), (62, true, 112), (63, true, 112), (64, true, 112), (65, true, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R255J225t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
