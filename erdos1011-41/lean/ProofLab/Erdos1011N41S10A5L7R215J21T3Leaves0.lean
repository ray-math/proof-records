import ProofLab.Erdos1011N41S10A5L7R215J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R215J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 215 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 215 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R215J21t3_sparse0)
    (cert := [(0, true, 10), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 5), (13, true, 5), (14, true, 10), (15, true, 10), (16, true, 22), (17, true, 10), (18, true, 2), (19, true, 10), (20, true, 10), (21, true, 4), (22, true, 10), (23, true, 8), (24, true, 10), (25, true, 10), (26, true, 6), (27, true, 10), (28, true, 6), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 2), (33, true, 4), (34, true, 10), (35, true, 10), (36, true, 8), (37, true, 16), (38, true, 10), (39, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R215J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
