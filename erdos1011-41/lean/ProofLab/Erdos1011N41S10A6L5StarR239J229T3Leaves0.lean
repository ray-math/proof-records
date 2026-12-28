import ProofLab.Erdos1011N41S10A6L5StarR239J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J229t3_sparse0)
    (cert := [(0, true, 84), (1, true, 72), (2, true, 84), (3, true, 84), (4, true, 12), (5, true, 12), (6, true, 84), (7, true, 84), (8, true, 12), (9, true, 84), (10, true, 84), (11, true, 84), (12, true, 13), (13, true, 71), (14, true, 71), (15, true, 13), (16, true, 71), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 72), (21, true, 24), (22, true, 26), (23, true, 26), (24, true, 12), (25, true, 12), (26, true, 72), (27, true, 24), (28, true, 26), (29, true, 26), (30, true, 12), (31, true, 84), (32, true, 36), (33, true, 60), (34, true, 24), (35, true, 36), (36, true, 84), (37, true, 60), (38, true, 26), (39, true, 26), (40, true, 6), (41, true, 20), (42, true, 26), (43, true, 26), (44, true, 26), (45, true, 26), (46, true, 20), (47, true, 6), (48, true, 13), (49, true, 13), (50, true, 12), (51, true, 14), (52, true, 16), (53, true, 84), (54, true, 84), (55, true, 84), (56, true, 84), (57, true, 84), (58, true, 84), (59, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
