import ProofLab.Erdos1011N41S10A6L5StarR511J229T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t5_sparse0)
    (cert := [(0, true, 126), (1, true, 18), (2, true, 108), (3, true, 102), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 126), (11, true, 126), (12, true, 126), (13, true, 20), (14, true, 6), (15, true, 112), (16, true, 112), (17, true, 70), (18, true, 14), (19, true, 14), (20, true, 112), (21, true, 98), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 106), (28, true, 40), (29, true, 6), (30, true, 6), (31, true, 112), (32, true, 98), (33, true, 84), (34, true, 14), (35, true, 56), (36, true, 42), (37, true, 98), (38, true, 28), (39, true, 28), (40, true, 28), (41, true, 14), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 43), (49, true, 14), (50, true, 126), (51, true, 126), (52, true, 126), (53, true, 106), (54, true, 126), (55, true, 126), (56, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
