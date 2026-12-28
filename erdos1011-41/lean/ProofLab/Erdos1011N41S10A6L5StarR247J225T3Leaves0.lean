import ProofLab.Erdos1011N41S10A6L5StarR247J225T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R247J225t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 247 225 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 247 225 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R247J225t3_sparse0)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 14), (11, true, 126), (12, true, 20), (13, true, 70), (14, true, 14), (15, true, 126), (16, true, 20), (17, true, 70), (18, true, 14), (19, true, 126), (20, true, 70), (21, true, 70), (22, true, 56), (23, true, 98), (24, true, 112), (25, true, 126), (26, true, 70), (27, true, 70), (28, true, 70), (29, true, 20), (30, true, 20), (31, true, 70), (32, true, 30), (33, true, 50), (34, true, 10), (35, true, 20), (36, true, 70), (37, true, 30), (38, true, 60), (39, true, 45), (40, true, 25), (41, true, 70), (42, true, 70), (43, true, 70), (44, true, 70), (45, true, 70), (46, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R247J225t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
