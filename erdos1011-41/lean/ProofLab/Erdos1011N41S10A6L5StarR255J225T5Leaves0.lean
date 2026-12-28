import ProofLab.Erdos1011N41S10A6L5StarR255J225T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J225t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J225t5_sparse0)
    (cert := [(0, true, 56), (1, true, 56), (2, true, 56), (3, true, 56), (4, true, 56), (5, true, 56), (6, true, 56), (7, true, 56), (8, true, 56), (9, true, 56), (10, true, 70), (11, true, 46), (12, true, 10), (13, true, 36), (14, true, 56), (15, true, 56), (16, true, 14), (17, true, 56), (18, true, 56), (19, true, 14), (20, true, 56), (21, true, 56), (22, true, 14), (23, true, 56), (24, true, 56), (25, true, 14), (26, true, 26), (27, true, 20), (28, true, 46), (29, true, 30), (30, true, 6), (31, true, 10), (32, true, 46), (33, true, 56), (34, true, 56), (35, true, 56), (36, true, 4), (37, true, 46), (38, true, 17), (39, true, 56), (40, true, 56), (41, true, 56), (42, true, 56), (43, true, 56), (44, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J225t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
