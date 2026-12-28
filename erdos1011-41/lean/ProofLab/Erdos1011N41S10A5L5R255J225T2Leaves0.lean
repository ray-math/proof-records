import ProofLab.Erdos1011N41S10A5L5R255J225T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J225t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 225 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 225 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J225t2_sparse0)
    (cert := [(0, true, 30), (1, true, 80), (2, true, 80), (3, true, 80), (4, true, 80), (5, true, 80), (6, true, 80), (7, true, 80), (8, true, 80), (9, true, 80), (10, true, 8), (11, true, 25), (12, true, 25), (13, true, 25), (14, true, 25), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 80), (21, true, 25), (22, true, 25), (23, true, 25), (24, true, 25), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 72), (30, true, 16), (31, true, 10), (32, true, 55), (33, true, 40), (34, true, 55), (35, true, 10), (36, true, 40), (37, true, 50), (38, true, 55), (39, true, 45), (40, true, 5), (41, true, 55), (42, true, 50), (43, true, 50), (44, true, 45), (45, true, 5), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 40), (50, true, 48), (51, true, 8), (52, true, 8), (53, true, 16), (54, true, 72), (55, true, 8), (56, true, 24), (57, true, 64), (58, true, 24), (59, true, 64), (60, true, 8), (61, true, 17), (62, true, 15), (63, true, 80), (64, true, 80), (65, true, 80), (66, true, 80), (67, true, 72), (68, true, 80), (69, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J225t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
