import ProofLab.Erdos1011N41S8L7R191J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J149t3_sparse0)
    (cert := [(0, true, 32), (1, true, 11), (2, true, 9), (3, true, 24), (4, true, 20), (5, true, 20), (6, true, 17), (7, true, 12), (8, true, 27), (9, true, 27), (10, true, 32), (11, true, 2), (12, true, 3), (13, true, 3), (14, true, 29), (15, true, 2), (16, true, 12), (17, true, 2), (18, true, 2), (19, true, 12), (20, true, 1), (21, true, 13), (22, true, 9), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 15), (29, true, 17), (30, true, 16), (31, true, 27), (32, true, 30), (33, true, 30), (34, true, 15), (35, true, 12), (36, true, 3), (37, true, 2)])
    (bcert := [(166, false, 5), (172, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
