import ProofLab.Erdos1011N41S9A4L7R255J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R255J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 255 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R255J149t3_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 8), (3, true, 14), (4, true, 14), (5, true, 4), (6, true, 4), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 8), (13, true, 6), (14, true, 12), (15, true, 12), (16, true, 10), (17, true, 14), (18, true, 12), (19, true, 8), (20, true, 2), (21, true, 6), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 8), (26, true, 12), (27, true, 10), (28, true, 10), (29, true, 4), (30, true, 4), (31, true, 2), (32, true, 14), (33, true, 14), (34, true, 14), (35, true, 5), (36, true, 2), (37, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R255J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
