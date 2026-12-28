import ProofLab.Erdos1011N41S8L7R159J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R159J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 159 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 159 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R159J149t3_sparse0)
    (cert := [(0, true, 3), (1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 2), (6, true, 1), (7, true, 4), (8, true, 3), (9, true, 3), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 3), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 3), (27, true, 3), (28, true, 2), (29, true, 1)])
    (bcert := [(166, false, 1), (172, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R159J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
