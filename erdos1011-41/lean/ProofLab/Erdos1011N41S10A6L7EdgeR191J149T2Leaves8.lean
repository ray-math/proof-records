import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse8)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 2), (25, true, 2), (26, true, 20), (27, true, 12), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 20), (32, true, 8), (33, true, 2), (34, true, 2), (35, true, 20), (36, true, 18), (37, true, 18), (38, true, 9), (39, true, 18), (40, true, 18), (41, true, 36), (42, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R191J149t2_sparse8_subset r hr


end ProofLab.Erdos1011N41
