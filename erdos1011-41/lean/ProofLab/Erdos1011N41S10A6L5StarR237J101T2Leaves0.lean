import ProofLab.Erdos1011N41S10A6L5StarR237J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R237J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 237 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 237 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R237J101t2_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 18), (4, true, 18), (5, true, 9), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 8), (13, true, 22), (14, true, 6), (15, true, 14), (16, true, 22), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 14), (26, true, 22), (27, true, 22), (28, true, 14), (29, true, 4), (30, true, 22), (31, true, 16), (32, true, 8), (33, true, 22), (34, true, 8), (35, true, 18), (36, true, 18), (37, true, 18), (38, true, 18), (39, true, 18), (40, true, 18), (41, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R237J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
