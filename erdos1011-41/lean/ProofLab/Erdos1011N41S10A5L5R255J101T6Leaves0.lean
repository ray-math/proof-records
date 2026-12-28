import ProofLab.Erdos1011N41S10A5L5R255J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t6_sparse0)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 24), (10, true, 24), (11, true, 12), (12, true, 24), (13, true, 30), (14, true, 16), (15, true, 16), (16, true, 24), (17, true, 8), (18, true, 24), (19, true, 24), (20, true, 6), (21, true, 24), (22, true, 24), (23, true, 6), (24, true, 24), (25, true, 24), (26, true, 6), (27, true, 24), (28, true, 8), (29, true, 24), (30, true, 8), (31, true, 24), (32, true, 8), (33, true, 8), (34, true, 24), (35, true, 24), (36, true, 24), (37, true, 6), (38, true, 5), (39, true, 22), (40, true, 24), (41, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
