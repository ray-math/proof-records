import ProofLab.Erdos1011N41S10A6L5StarR127J97T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J97t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 97 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J97t3_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 22), (9, true, 8), (10, true, 5), (11, true, 3), (12, true, 5), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 2), (17, true, 4), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 6), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 2), (26, true, 4), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 6), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 3), (35, true, 3), (36, true, 15), (37, true, 8), (38, true, 8), (39, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J97t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
