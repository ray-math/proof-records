import ProofLab.Erdos1011N41S10A5L7R471J149T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R471J149t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 471 149 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R471J149t5_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 18), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 18), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 36), (11, true, 30), (12, true, 6), (13, true, 36), (14, true, 14), (15, true, 22), (16, true, 22), (17, true, 14), (18, true, 38), (19, true, 44), (20, true, 8), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 36), (33, true, 36), (34, true, 44), (35, true, 8), (36, true, 30), (37, true, 8), (38, true, 26), (39, true, 44), (40, true, 9), (41, true, 18), (42, true, 18), (43, true, 18), (44, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R471J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
