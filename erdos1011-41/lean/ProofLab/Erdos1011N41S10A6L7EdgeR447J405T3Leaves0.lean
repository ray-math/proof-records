import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t3_sparse0)
    (cert := [(0, true, 15), (1, true, 15), (2, true, 15), (3, true, 15), (4, true, 15), (5, true, 15), (6, true, 15), (7, true, 15), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 5), (12, true, 15), (13, true, 15), (14, true, 5), (15, true, 15), (16, true, 15), (17, true, 15), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 11), (24, true, 6), (25, true, 13), (26, true, 11), (27, true, 11), (28, true, 8), (29, true, 6), (30, true, 21), (31, true, 5), (32, true, 15), (33, true, 5), (34, true, 15), (35, true, 5), (36, true, 10), (37, true, 15), (38, true, 15), (39, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R447J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
