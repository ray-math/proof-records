import ProofLab.Erdos1011N41S9A5L5R255J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t4_sparse0)
    (cert := [(0, true, 6), (1, true, 5), (2, true, 1), (3, true, 6), (4, true, 1), (5, true, 5), (6, true, 1), (7, true, 5), (8, true, 2), (9, true, 6), (10, true, 4), (11, true, 6), (12, true, 6), (13, true, 1), (14, true, 18), (15, true, 6), (16, true, 6), (17, true, 4), (18, true, 6), (19, true, 4), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 4), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 4), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 10), (34, true, 1), (35, true, 1), (36, true, 5)])
    (bcert := [(358, false, 8), (364, false, 8), (372, false, 8), (484, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
