import ProofLab.Erdos1011N41S10A5L7R191J133T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J133t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 133 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 133 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J133t3_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (2, true, 44), (3, true, 10), (4, true, 34), (5, true, 44), (6, true, 44), (7, true, 44), (8, true, 44), (9, true, 44), (10, true, 44), (11, true, 44), (12, true, 24), (13, true, 44), (14, true, 10), (15, true, 66), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 10), (23, true, 8), (24, true, 2), (25, true, 10), (26, true, 10), (27, true, 44), (28, true, 34), (29, true, 24), (30, true, 18), (31, true, 24), (32, true, 36), (33, true, 44), (34, true, 16), (35, true, 34), (36, true, 44), (37, true, 42), (38, true, 34), (39, true, 10), (40, true, 44), (41, true, 22), (42, true, 44), (43, true, 44), (44, true, 22), (45, true, 10), (46, true, 45), (47, true, 44), (48, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J133t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
