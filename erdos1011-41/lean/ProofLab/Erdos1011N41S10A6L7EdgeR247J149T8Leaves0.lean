import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T8Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t8_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 8 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 8 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t8_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (2, true, 7), (3, true, 7), (4, true, 7), (5, true, 7), (6, true, 7), (7, true, 5), (8, true, 7), (9, true, 7), (10, true, 21), (11, true, 7), (12, true, 7), (13, true, 2), (14, true, 2), (15, true, 7), (16, true, 7), (17, true, 7), (18, true, 7), (19, true, 2), (20, true, 7), (21, true, 7), (22, true, 7), (23, true, 7), (24, true, 7), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 7), (33, true, 7), (34, true, 3), (35, true, 1), (36, true, 7), (37, true, 5), (38, true, 2), (39, true, 12), (40, true, 7), (41, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
