import ProofLab.Erdos1011N41S10A6L7EdgeR431J393T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R431J393t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 431 393 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 431 393 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R431J393t2_sparse0)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 6), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 2), (9, true, 8), (10, true, 6), (11, true, 2), (12, true, 2), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 2), (17, true, 2), (18, true, 6), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 4), (25, true, 10), (26, true, 2), (27, true, 12), (28, true, 2), (29, true, 8), (30, true, 14), (31, true, 2), (32, true, 8), (33, true, 6), (34, true, 4), (35, true, 8), (36, true, 2), (37, true, 8), (38, true, 2), (39, true, 5), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R431J393t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
