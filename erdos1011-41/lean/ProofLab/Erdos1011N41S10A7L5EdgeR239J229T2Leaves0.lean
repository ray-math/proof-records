import ProofLab.Erdos1011N41S10A7L5EdgeR239J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R239J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 239 229 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 239 229 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R239J229t2_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 1), (20, true, 9), (21, true, 2), (22, true, 8), (23, true, 1), (24, true, 9), (25, true, 5), (26, true, 5), (27, true, 4), (28, true, 6), (29, true, 9), (30, true, 9), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R239J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
