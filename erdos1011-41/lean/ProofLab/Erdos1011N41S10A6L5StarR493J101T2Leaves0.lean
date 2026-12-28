import ProofLab.Erdos1011N41S10A6L5StarR493J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R493J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 493 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 493 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R493J101t2_sparse0)
    (cert := [(0, true, 18), (1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 18), (6, true, 18), (7, true, 9), (8, true, 9), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 4), (21, true, 2), (22, true, 12), (23, true, 10), (24, true, 8), (25, true, 16), (26, true, 20), (27, true, 18), (28, true, 18), (29, true, 2), (30, true, 2), (31, true, 20), (32, true, 10), (33, true, 2), (34, true, 2), (35, true, 20), (36, true, 9), (37, true, 18), (38, true, 18), (39, true, 18), (40, true, 18), (41, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R493J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
