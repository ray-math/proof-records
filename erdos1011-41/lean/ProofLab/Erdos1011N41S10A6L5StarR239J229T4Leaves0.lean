import ProofLab.Erdos1011N41S10A6L5StarR239J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J229t4_sparse0)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 5), (11, true, 25), (12, true, 25), (13, true, 5), (14, true, 25), (15, true, 54), (16, true, 6), (17, true, 10), (18, true, 10), (19, true, 54), (20, true, 6), (21, true, 10), (22, true, 10), (23, true, 6), (24, true, 54), (25, true, 30), (26, true, 30), (27, true, 24), (28, true, 42), (29, true, 54), (30, true, 48), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 5), (40, true, 5), (41, true, 10), (42, true, 20), (43, true, 30), (44, true, 30), (45, true, 30), (46, true, 30), (47, true, 30), (48, true, 30), (49, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
