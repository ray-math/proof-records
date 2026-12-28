import ProofLab.Erdos1011N41S10A6L5StarR511J485T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J485t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 485 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J485t3_sparse0)
    (cert := [(0, true, 44), (1, true, 16), (2, true, 44), (3, true, 30), (4, true, 44), (5, true, 28), (6, true, 44), (7, true, 44), (8, true, 44), (9, true, 44), (10, true, 30), (11, true, 60), (12, true, 60), (13, true, 28), (14, true, 14), (15, true, 14), (16, true, 74), (17, true, 74), (18, true, 135), (19, true, 119), (20, true, 15), (21, true, 105), (22, true, 74), (23, true, 30), (24, true, 14), (25, true, 120), (26, true, 28), (27, true, 2), (28, true, 12), (29, true, 12), (30, true, 2), (31, true, 26), (32, true, 2), (33, true, 14), (34, true, 14), (35, true, 4), (36, true, 18), (37, true, 6), (38, true, 14), (39, true, 14), (40, true, 28), (41, true, 14), (42, true, 14), (43, true, 4), (44, true, 24), (45, true, 14), (46, true, 28), (47, true, 14), (48, true, 14), (49, true, 8), (50, true, 14), (51, true, 44), (52, true, 44), (53, true, 44), (54, true, 14), (55, true, 16), (56, true, 44), (57, true, 44), (58, true, 44), (59, true, 44), (60, true, 44), (61, true, 44), (62, true, 44)])
    (bcert := [(102, false, 30), (108, false, 30), (116, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J485t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
