import ProofLab.Erdos1011N41S8L7R215J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R215J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 149 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 149 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R215J149t3_sparse0)
    (cert := [(0, true, 3), (1, true, 5), (2, true, 5), (3, true, 8), (4, true, 5), (5, true, 4), (6, true, 8), (7, true, 4), (8, true, 8), (9, true, 5), (10, true, 5), (11, true, 2), (12, true, 1), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 3), (20, true, 3), (21, true, 1), (22, true, 2), (23, true, 3), (24, true, 5), (25, true, 5), (26, true, 8), (27, true, 8), (28, true, 5), (29, true, 3)])
    (bcert := [(110, false, 10), (134, false, 6), (172, false, 5), (174, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R215J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
