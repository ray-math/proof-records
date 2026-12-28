import ProofLab.Erdos1011N41S10A5L5R509J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J101t3_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 30), (19, true, 20), (20, true, 20), (21, true, 14), (22, true, 12), (23, true, 14), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 14), (29, true, 12), (30, true, 14), (31, true, 4), (32, true, 4), (33, true, 20), (34, true, 20), (35, true, 10), (36, true, 10), (37, true, 20), (38, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
