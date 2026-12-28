import ProofLab.Erdos1011N41S10A5L7R191J137T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R191J137t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 137 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 191 137 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R191J137t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 2), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 10), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 2), (24, true, 4), (25, true, 2), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 2), (30, true, 4), (31, true, 4), (32, true, 2), (33, true, 4), (34, true, 7), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R191J137t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
