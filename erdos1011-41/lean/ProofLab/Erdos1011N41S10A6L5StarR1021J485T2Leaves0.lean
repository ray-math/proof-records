import ProofLab.Erdos1011N41S10A6L5StarR1021J485T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R1021J485t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1021 485 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 1021 485 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R1021J485t2_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 3), (17, true, 2), (18, true, 6), (19, true, 4), (20, true, 1), (21, true, 5), (22, true, 2), (23, true, 2), (24, true, 5), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1)])
    (bcert := [(108, false, 1), (116, false, 1), (612, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R1021J485t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
