import ProofLab.Erdos1011N41S10A6L7EdgeR439J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R439J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 439 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 439 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R439J149t2_sparse0)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 36), (3, true, 36), (4, true, 36), (5, true, 36), (6, true, 36), (7, true, 18), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 36), (12, true, 18), (13, true, 36), (14, true, 36), (15, true, 54), (16, true, 8), (17, true, 46), (18, true, 54), (19, true, 18), (20, true, 36), (21, true, 54), (22, true, 60), (23, true, 48), (24, true, 36), (25, true, 18), (26, true, 36), (27, true, 18), (28, true, 30), (29, true, 24), (30, true, 16), (31, true, 38), (32, true, 32), (33, true, 62), (34, true, 14), (35, true, 26), (36, true, 8), (37, true, 2), (38, true, 62), (39, true, 8), (40, true, 27), (41, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R439J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
