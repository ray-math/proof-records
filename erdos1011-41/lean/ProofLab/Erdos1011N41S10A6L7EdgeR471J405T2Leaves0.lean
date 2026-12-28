import ProofLab.Erdos1011N41S10A6L7EdgeR471J405T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R471J405t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 471 405 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 471 405 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R471J405t2_sparse0)
    (cert := [(0, true, 10), (1, true, 20), (2, true, 10), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 30), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 7), (14, true, 43), (15, true, 2), (16, true, 48), (17, true, 4), (18, true, 46), (19, true, 23), (20, true, 41), (21, true, 39), (22, true, 43), (23, true, 25), (24, true, 25), (25, true, 5), (26, true, 5), (27, true, 20), (28, true, 10), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 10), (33, true, 10), (34, true, 20), (35, true, 20), (36, true, 25), (37, true, 20), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R471J405t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
