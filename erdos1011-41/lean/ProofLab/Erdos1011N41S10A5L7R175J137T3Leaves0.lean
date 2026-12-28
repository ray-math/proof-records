import ProofLab.Erdos1011N41S10A5L7R175J137T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R175J137t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 175 137 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 175 137 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R175J137t3_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 4), (9, true, 5), (10, true, 5), (11, true, 1), (12, true, 5), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 2), (18, true, 1), (19, true, 1), (20, true, 2), (21, true, 2), (22, true, 1), (23, true, 2), (24, true, 1), (25, true, 3), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 3), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 3), (40, true, 2), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R175J137t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
