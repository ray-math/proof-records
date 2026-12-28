import ProofLab.Erdos1011N41S10A6L5StarR1021J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1021J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1021 229 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1021 229 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1021J229t2_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 32), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 28), (13, true, 28), (14, true, 14), (15, true, 14), (16, true, 4), (17, true, 14), (18, true, 28), (19, true, 10), (20, true, 14), (21, true, 24), (22, true, 14), (23, true, 14), (24, true, 28), (25, true, 14), (26, true, 24), (27, true, 10), (28, true, 14), (29, true, 14), (30, true, 10), (31, true, 4), (32, true, 4), (33, true, 2), (34, true, 4), (35, true, 4), (36, true, 2), (37, true, 5), (38, true, 18), (39, true, 14), (40, true, 10), (41, true, 14), (42, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1021J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
