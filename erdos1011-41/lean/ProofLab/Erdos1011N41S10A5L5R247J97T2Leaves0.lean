import ProofLab.Erdos1011N41S10A5L5R247J97T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R247J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 247 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 247 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R247J97t2_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 36), (9, true, 9), (10, true, 18), (11, true, 4), (12, true, 32), (13, true, 8), (14, true, 8), (15, true, 20), (16, true, 9), (17, true, 18), (18, true, 36), (19, true, 36), (20, true, 18), (21, true, 18), (22, true, 8), (23, true, 40), (24, true, 24), (25, true, 18), (26, true, 18), (27, true, 9), (28, true, 18), (29, true, 9), (30, true, 18), (31, true, 18), (32, true, 9), (33, true, 9), (34, true, 18), (35, true, 12), (36, true, 24), (37, true, 8), (38, true, 20), (39, true, 44), (40, true, 26), (41, true, 26), (42, true, 36), (43, true, 9), (44, true, 9), (45, true, 18), (46, true, 18), (47, true, 18), (48, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R247J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
