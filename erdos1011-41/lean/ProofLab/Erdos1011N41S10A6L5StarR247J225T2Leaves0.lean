import ProofLab.Erdos1011N41S10A6L5StarR247J225T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R247J225t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 247 225 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 247 225 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R247J225t2_sparse0)
    (cert := [(0, true, 20), (1, true, 10), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 2), (14, true, 23), (15, true, 5), (16, true, 20), (17, true, 5), (18, true, 5), (19, true, 2), (20, true, 23), (21, true, 5), (22, true, 20), (23, true, 16), (24, true, 9), (25, true, 15), (26, true, 10), (27, true, 3), (28, true, 16), (29, true, 18), (30, true, 14), (31, true, 10), (32, true, 15), (33, true, 10), (34, true, 5), (35, true, 5), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 5), (42, true, 5), (43, true, 20), (44, true, 20), (45, true, 20), (46, true, 20), (47, true, 20), (48, true, 20), (49, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R247J225t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
