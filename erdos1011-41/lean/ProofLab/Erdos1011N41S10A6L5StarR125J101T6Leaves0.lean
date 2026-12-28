import ProofLab.Erdos1011N41S10A6L5StarR125J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t6_sparse0)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 8), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 154), (7, true, 20), (8, true, 28), (9, true, 28), (10, true, 20), (11, true, 8), (12, true, 12), (13, true, 28), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 28), (19, true, 28), (20, true, 14), (21, true, 28), (22, true, 28), (23, true, 28), (24, true, 28), (25, true, 28), (26, true, 14), (27, true, 28), (28, true, 28), (29, true, 4), (30, true, 16), (31, true, 20), (32, true, 28), (33, true, 28), (34, true, 12), (35, true, 8), (36, true, 28), (37, true, 20), (38, true, 8), (39, true, 16), (40, true, 24), (41, true, 24), (42, true, 67), (43, true, 28), (44, true, 28), (45, true, 28), (46, true, 20), (47, true, 28), (48, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
