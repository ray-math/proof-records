import ProofLab.Erdos1011N41S10A5L7R983J405T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R983J405t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 983 405 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 983 405 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R983J405t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 20), (10, true, 15), (11, true, 15), (12, true, 3), (13, true, 18), (14, true, 24), (15, true, 15), (16, true, 5), (17, true, 5), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 15), (28, true, 15), (29, true, 9), (30, true, 18), (31, true, 18), (32, true, 23), (33, true, 20), (34, true, 33), (35, true, 15), (36, true, 10), (37, true, 10), (38, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R983J405t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
