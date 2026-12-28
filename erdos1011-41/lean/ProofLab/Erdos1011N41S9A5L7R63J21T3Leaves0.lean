import ProofLab.Erdos1011N41S9A5L7R63J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R63J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 63 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 63 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R63J21t3_sparse0)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 36), (3, true, 36), (4, true, 36), (5, true, 36), (6, true, 36), (7, true, 36), (8, true, 36), (9, true, 16), (10, true, 46), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 16), (17, true, 4), (18, true, 36), (19, true, 36), (20, true, 10), (21, true, 20), (22, true, 16), (23, true, 16), (24, true, 36), (25, true, 16), (26, true, 18), (27, true, 16), (28, true, 36), (29, true, 18), (30, true, 32), (31, true, 26), (32, true, 36), (33, true, 20), (34, true, 20), (35, true, 21), (36, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R63J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
