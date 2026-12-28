import ProofLab.Erdos1011N41S10A5L7R471J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t4_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 6), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 6), (7, true, 3), (8, true, 6), (9, true, 6), (10, true, 12), (11, true, 10), (12, true, 8), (13, true, 18), (14, true, 12), (15, true, 6), (16, true, 16), (17, true, 2), (18, true, 14), (19, true, 22), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 2), (33, true, 16), (34, true, 4), (35, true, 14), (36, true, 20), (37, true, 16), (38, true, 16), (39, true, 22), (40, true, 4), (41, true, 8), (42, true, 9), (43, true, 6), (44, true, 6), (45, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
