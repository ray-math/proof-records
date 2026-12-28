import ProofLab.Erdos1011N41S10A6L7EdgeR245J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R245J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 245 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 245 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R245J149t2_sparse0)
    (cert := [(0, true, 10), (1, true, 70), (2, true, 60), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 28), (13, true, 28), (14, true, 56), (15, true, 50), (16, true, 42), (17, true, 14), (18, true, 56), (19, true, 30), (20, true, 20), (21, true, 50), (22, true, 56), (23, true, 14), (24, true, 42), (25, true, 42), (26, true, 70), (27, true, 14), (28, true, 14), (29, true, 42), (30, true, 14), (31, true, 42), (32, true, 28), (33, true, 28), (34, true, 70), (35, true, 40), (36, true, 10), (37, true, 10), (38, true, 40), (39, true, 20), (40, true, 30), (41, true, 30), (42, true, 20), (43, true, 50), (44, true, 50), (45, true, 70), (46, true, 20), (47, true, 30), (48, true, 21), (49, true, 4), (50, true, 10), (51, true, 70), (52, true, 70), (53, true, 70), (54, true, 70), (55, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R245J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
