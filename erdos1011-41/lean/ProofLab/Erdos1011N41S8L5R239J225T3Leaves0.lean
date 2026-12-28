import ProofLab.Erdos1011N41S8L5R239J225T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R239J225t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 225 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 239 225 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R239J225t3_sparse0)
    (cert := [(0, true, 10), (1, true, 16), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 6), (7, true, 10), (8, true, 10), (9, true, 6), (10, true, 10), (11, true, 2), (12, true, 10), (13, true, 4), (14, true, 10), (15, true, 8), (16, true, 10), (17, true, 8), (18, true, 4), (19, true, 10), (20, true, 2), (21, true, 10), (22, true, 13), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10)])
    (bcert := [(102, false, 26), (104, false, 26), (108, false, 26), (110, false, 42), (118, false, 42), (120, false, 42)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R239J225t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
