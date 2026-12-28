import ProofLab.Erdos1011N41S10A5L7R245J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R245J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R245J149t3_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 4), (9, true, 10), (10, true, 8), (11, true, 2), (12, true, 4), (13, true, 12), (14, true, 10), (15, true, 10), (16, true, 4), (17, true, 12), (18, true, 4), (19, true, 12), (20, true, 4), (21, true, 6), (22, true, 10), (23, true, 2), (24, true, 2), (25, true, 12), (26, true, 6), (27, true, 2), (28, true, 2), (29, true, 8), (30, true, 2), (31, true, 10), (32, true, 12), (33, true, 2), (34, true, 12), (35, true, 8), (36, true, 8), (37, true, 12), (38, true, 4), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 12), (44, true, 4), (45, true, 12), (46, true, 4), (47, true, 5), (48, true, 3), (49, true, 12), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R245J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
