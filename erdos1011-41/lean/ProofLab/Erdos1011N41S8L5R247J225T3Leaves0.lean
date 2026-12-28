import ProofLab.Erdos1011N41S8L5R247J225T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R247J225t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 247 225 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 247 225 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R247J225t3_sparse0)
    (cert := [(0, true, 4), (1, true, 1), (2, true, 12), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 3), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 3), (16, true, 2), (17, true, 4), (18, true, 2), (19, true, 4), (20, true, 3), (21, true, 5), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4)])
    (bcert := [(102, false, 11), (104, false, 11), (110, false, 23), (116, false, 11), (118, false, 18), (120, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R247J225t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
