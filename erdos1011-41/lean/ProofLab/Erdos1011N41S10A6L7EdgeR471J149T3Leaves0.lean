import ProofLab.Erdos1011N41S10A6L7EdgeR471J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R471J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 471 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 471 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R471J149t3_sparse0)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 45), (7, true, 27), (8, true, 27), (9, true, 11), (10, true, 43), (11, true, 54), (12, true, 54), (13, true, 54), (14, true, 11), (15, true, 65), (16, true, 22), (17, true, 13), (18, true, 15), (19, true, 27), (20, true, 27), (21, true, 18), (22, true, 27), (23, true, 27), (24, true, 18), (25, true, 27), (26, true, 27), (27, true, 27), (28, true, 9), (29, true, 9), (30, true, 27), (31, true, 2), (32, true, 52), (33, true, 54), (34, true, 11), (35, true, 50), (36, true, 65), (37, true, 38), (38, true, 65), (39, true, 9), (40, true, 18), (41, true, 18), (42, true, 27), (43, true, 27), (44, true, 27), (45, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R471J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
