import ProofLab.Erdos1011N41S10A5L7R447J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J149t2_sparse0)
    (cert := [(0, true, 14), (1, true, 7), (2, true, 7), (3, true, 14), (4, true, 7), (5, true, 14), (6, true, 7), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 12), (15, true, 14), (16, true, 8), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 8), (24, true, 12), (25, true, 4), (26, true, 10), (27, true, 8), (28, true, 6), (29, true, 4), (30, true, 14), (31, true, 8), (32, true, 6), (33, true, 2), (34, true, 14), (35, true, 2), (36, true, 12), (37, true, 4), (38, true, 8), (39, true, 4), (40, true, 4), (41, true, 2), (42, true, 2), (43, true, 9), (44, true, 14), (45, true, 14), (46, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
