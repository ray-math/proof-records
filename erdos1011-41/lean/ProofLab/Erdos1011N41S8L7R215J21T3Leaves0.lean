import ProofLab.Erdos1011N41S8L7R215J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R215J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R215J21t3_sparse0)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 4), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 4), (13, true, 4), (14, true, 6), (15, true, 4), (16, true, 2), (17, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 4), (24, true, 4), (25, true, 8), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 4), (32, true, 1), (33, true, 4), (34, true, 2), (35, true, 2)])
    (bcert := [(268, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R215J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
