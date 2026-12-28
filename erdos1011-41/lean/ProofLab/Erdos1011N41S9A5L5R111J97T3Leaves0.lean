import ProofLab.Erdos1011N41S9A5L5R111J97T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R111J97t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 97 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 97 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R111J97t3_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 30), (8, true, 20), (9, true, 20), (10, true, 4), (11, true, 16), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 9), (17, true, 29), (18, true, 9), (19, true, 5), (20, true, 36), (21, true, 7), (22, true, 7), (23, true, 7), (24, true, 27), (25, true, 36), (26, true, 20), (27, true, 20), (28, true, 10), (29, true, 20), (30, true, 10), (31, true, 20), (32, true, 10), (33, true, 15), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R111J97t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
