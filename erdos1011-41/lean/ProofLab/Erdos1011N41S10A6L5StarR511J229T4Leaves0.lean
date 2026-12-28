import ProofLab.Erdos1011N41S10A6L5StarR511J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t4_sparse0)
    (cert := [(0, true, 70), (1, true, 30), (2, true, 40), (3, true, 30), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 10), (14, true, 10), (15, true, 70), (16, true, 70), (17, true, 42), (18, true, 28), (19, true, 70), (20, true, 70), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 60), (27, true, 20), (28, true, 10), (29, true, 10), (30, true, 70), (31, true, 28), (32, true, 28), (33, true, 14), (34, true, 56), (35, true, 14), (36, true, 28), (37, true, 56), (38, true, 42), (39, true, 70), (40, true, 70), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 25), (48, true, 70), (49, true, 70), (50, true, 70), (51, true, 60), (52, true, 70), (53, true, 70), (54, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R511J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
