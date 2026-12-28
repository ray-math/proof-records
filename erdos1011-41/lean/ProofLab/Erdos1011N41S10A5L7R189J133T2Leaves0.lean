import ProofLab.Erdos1011N41S10A5L7R189J133T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R189J133t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 189 133 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 189 133 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R189J133t2_sparse0)
    (cert := [(0, true, 54), (1, true, 54), (2, true, 54), (3, true, 54), (4, true, 54), (5, true, 54), (6, true, 54), (7, true, 54), (8, true, 54), (9, true, 44), (10, true, 54), (11, true, 32), (12, true, 72), (13, true, 32), (14, true, 32), (15, true, 32), (16, true, 22), (17, true, 10), (18, true, 32), (19, true, 32), (20, true, 22), (21, true, 10), (22, true, 10), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 44), (28, true, 48), (29, true, 32), (30, true, 22), (31, true, 54), (32, true, 54), (33, true, 22), (34, true, 6), (35, true, 54), (36, true, 54), (37, true, 18), (38, true, 54), (39, true, 54), (40, true, 18), (41, true, 36), (42, true, 54), (43, true, 36), (44, true, 32), (45, true, 31), (46, true, 54), (47, true, 54), (48, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R189J133t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
