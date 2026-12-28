import ProofLab.Erdos1011N41S10A6L7EdgeR501J405T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R501J405t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 501 405 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R501J405t3_sparse0)
    (cert := [(0, true, 10), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 20), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 30), (13, true, 30), (14, true, 24), (15, true, 6), (16, true, 12), (17, true, 18), (18, true, 10), (19, true, 24), (20, true, 6), (21, true, 30), (22, true, 6), (23, true, 12), (24, true, 18), (25, true, 36), (26, true, 30), (27, true, 12), (28, true, 18), (29, true, 30), (30, true, 30), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 20), (41, true, 10), (42, true, 5), (43, true, 10), (44, true, 30), (45, true, 20), (46, true, 30), (47, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R501J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
