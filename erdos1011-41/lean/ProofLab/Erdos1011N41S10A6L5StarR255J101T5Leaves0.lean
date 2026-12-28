import ProofLab.Erdos1011N41S10A6L5StarR255J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J101t5_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 10), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 6), (21, true, 6), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 6), (34, true, 6), (35, true, 4), (36, true, 4), (37, true, 6), (38, true, 2), (39, true, 2), (40, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
