import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t5_sparse0)
    (cert := [(0, true, 39), (1, true, 39), (2, true, 39), (3, true, 39), (4, true, 39), (5, true, 39), (6, true, 39), (7, true, 39), (8, true, 39), (9, true, 39), (10, true, 39), (11, true, 39), (12, true, 39), (13, true, 78), (14, true, 39), (15, true, 13), (16, true, 26), (17, true, 6), (18, true, 6), (19, true, 13), (20, true, 65), (21, true, 52), (22, true, 26), (23, true, 6), (24, true, 6), (25, true, 78), (26, true, 78), (27, true, 6), (28, true, 39), (29, true, 39), (30, true, 91), (31, true, 65), (32, true, 65), (33, true, 91), (34, true, 52), (35, true, 91), (36, true, 13), (37, true, 26), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 39), (43, true, 39), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 21), (48, true, 27), (49, true, 3), (50, true, 33), (51, true, 3), (52, true, 36), (53, true, 39), (54, true, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
