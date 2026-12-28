import ProofLab.Erdos1011N41S10A6L5StarR509J229T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R509J229t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R509J229t6_sparse0)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 25), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 15), (13, true, 15), (14, true, 5), (15, true, 15), (16, true, 15), (17, true, 18), (18, true, 9), (19, true, 18), (20, true, 15), (21, true, 15), (22, true, 15), (23, true, 15), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 15), (31, true, 20), (32, true, 15), (33, true, 18), (34, true, 9), (35, true, 18), (36, true, 3), (37, true, 33), (38, true, 30), (39, true, 5), (40, true, 10), (41, true, 30), (42, true, 30), (43, true, 5), (44, true, 30), (45, true, 25), (46, true, 30), (47, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R509J229t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
