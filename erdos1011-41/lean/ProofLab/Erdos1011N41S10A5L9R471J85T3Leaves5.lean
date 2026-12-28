import ProofLab.Erdos1011N41S10A5L9R471J85T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 ++ [⟨[(685, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t3_sparse5)
    (cert := [(0, true, 10), (1, true, 8), (2, true, 6), (3, true, 2), (4, true, 8), (5, true, 10), (6, true, 2), (7, true, 8), (8, true, 2), (9, true, 5), (10, true, 10), (11, true, 5), (12, true, 10), (13, true, 10), (14, true, 5), (15, true, 10), (16, true, 5), (17, true, 2), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 2), (22, true, 5), (23, true, 2), (24, true, 2), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 2), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 2), (34, true, 2), (35, true, 8), (36, true, 4), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 10), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 10), (45, true, 1), (46, true, 4), (47, true, 10), (48, true, 2), (49, true, 5), (50, true, 10), (51, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
