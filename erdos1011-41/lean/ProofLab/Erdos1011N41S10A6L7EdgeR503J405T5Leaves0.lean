import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R503J405t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R503J405t5_sparse0)
    (cert := [(0, true, 30), (1, true, 20), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 15), (16, true, 15), (17, true, 15), (18, true, 10), (19, true, 15), (20, true, 18), (21, true, 18), (22, true, 9), (23, true, 15), (24, true, 15), (25, true, 15), (26, true, 15), (27, true, 30), (28, true, 15), (29, true, 18), (30, true, 9), (31, true, 18), (32, true, 3), (33, true, 33), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 20), (41, true, 20), (42, true, 10), (43, true, 5), (44, true, 30), (45, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
