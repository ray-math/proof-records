import ProofLab.Erdos1011N41S10A5L7R245J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R245J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 245 149 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R245J149t4_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 54), (9, true, 4), (10, true, 12), (11, true, 4), (12, true, 12), (13, true, 4), (14, true, 12), (15, true, 6), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 6), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 8), (28, true, 8), (29, true, 12), (30, true, 4), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 12), (36, true, 4), (37, true, 12), (38, true, 4), (39, true, 16), (40, true, 17), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R245J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
