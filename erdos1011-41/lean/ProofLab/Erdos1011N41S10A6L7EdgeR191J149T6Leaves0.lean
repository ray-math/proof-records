import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 6 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 6 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t6_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 36), (11, true, 18), (12, true, 18), (13, true, 36), (14, true, 22), (15, true, 8), (16, true, 6), (17, true, 8), (18, true, 28), (19, true, 20), (20, true, 16), (21, true, 36), (22, true, 36), (23, true, 18), (24, true, 18), (25, true, 44), (26, true, 8), (27, true, 38), (28, true, 2), (29, true, 44), (30, true, 44), (31, true, 26), (32, true, 44), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 18), (37, true, 18), (38, true, 18), (39, true, 9), (40, true, 18), (41, true, 18), (42, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
