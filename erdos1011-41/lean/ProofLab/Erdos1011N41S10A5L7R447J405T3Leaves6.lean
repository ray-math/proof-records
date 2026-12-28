import ProofLab.Erdos1011N41S10A5L7R447J405T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t3_sparse6)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 13), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 7), (7, true, 13), (8, true, 20), (9, true, 20), (10, true, 7), (11, true, 20), (12, true, 20), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 13), (17, true, 20), (18, true, 20), (19, true, 7), (20, true, 6), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 20), (31, true, 1), (32, true, 12), (33, true, 13), (34, true, 13), (35, true, 3), (36, true, 10), (37, true, 13), (38, true, 6), (39, true, 7), (40, true, 13), (41, true, 5), (42, true, 1), (43, true, 7), (44, true, 13), (45, true, 3), (46, true, 7), (47, true, 7), (48, true, 20), (49, true, 20), (50, true, 20), (51, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse6_subset r hr


end ProofLab.Erdos1011N41
