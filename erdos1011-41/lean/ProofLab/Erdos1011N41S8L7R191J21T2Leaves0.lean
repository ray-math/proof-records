import ProofLab.Erdos1011N41S8L7R191J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J21t2_sparse0)
    (cert := [(0, true, 64), (1, true, 20), (2, true, 40), (3, true, 64), (4, true, 64), (5, true, 40), (6, true, 40), (7, true, 2), (8, true, 40), (9, true, 42), (10, true, 40), (11, true, 20), (12, true, 22), (13, true, 40), (14, true, 24), (15, true, 40), (16, true, 24), (17, true, 24), (18, true, 8), (19, true, 16), (20, true, 16), (21, true, 8), (22, true, 42), (23, true, 42), (24, true, 40), (25, true, 2), (26, true, 22), (27, true, 20), (28, true, 40), (29, true, 19), (30, true, 2), (31, true, 24), (32, true, 40), (33, true, 24)])
    (bcert := [(172, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
