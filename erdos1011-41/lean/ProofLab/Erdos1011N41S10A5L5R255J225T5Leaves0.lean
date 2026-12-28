import ProofLab.Erdos1011N41S10A5L5R255J225T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J225t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 225 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 225 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J225t5_sparse0)
    (cert := [(0, true, 26), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (6, true, 48), (7, true, 48), (8, true, 48), (9, true, 48), (10, true, 16), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 11), (15, true, 16), (16, true, 48), (17, true, 11), (18, true, 11), (19, true, 11), (20, true, 11), (21, true, 48), (22, true, 16), (23, true, 15), (24, true, 37), (25, true, 23), (26, true, 37), (27, true, 15), (28, true, 23), (29, true, 37), (30, true, 37), (31, true, 1), (32, true, 22), (33, true, 37), (34, true, 37), (35, true, 1), (36, true, 22), (37, true, 22), (38, true, 16), (39, true, 48), (40, true, 16), (41, true, 48), (42, true, 32), (43, true, 32), (44, true, 16), (45, true, 16), (46, true, 32), (47, true, 11), (48, true, 21), (49, true, 48), (50, true, 48), (51, true, 48), (52, true, 48), (53, true, 48), (54, true, 48), (55, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J225t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
