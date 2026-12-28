import ProofLab.Erdos1011N41S10A6L5StarR255J225T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J225t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 225 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J225t4_sparse0)
    (cert := [(0, true, 20), (1, true, 12), (2, true, 12), (3, true, 20), (4, true, 32), (5, true, 32), (6, true, 32), (7, true, 32), (8, true, 32), (9, true, 32), (10, true, 32), (11, true, 32), (12, true, 25), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 22), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 15), (24, true, 7), (25, true, 22), (26, true, 20), (27, true, 22), (28, true, 4), (29, true, 16), (30, true, 22), (31, true, 4), (32, true, 16), (33, true, 2), (34, true, 18), (35, true, 20), (36, true, 22), (37, true, 20), (38, true, 18), (39, true, 2), (40, true, 12), (41, true, 10), (42, true, 5), (43, true, 17), (44, true, 22), (45, true, 15), (46, true, 7), (47, true, 15), (48, true, 7), (49, true, 32), (50, true, 10), (51, true, 6), (52, true, 32), (53, true, 32), (54, true, 32), (55, true, 32), (56, true, 32), (57, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J225t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
