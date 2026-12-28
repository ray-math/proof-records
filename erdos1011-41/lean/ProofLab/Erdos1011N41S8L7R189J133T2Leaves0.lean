import ProofLab.Erdos1011N41S8L7R189J133T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R189J133t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 189 133 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 189 133 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R189J133t2_sparse0)
    (cert := [(0, true, 32), (1, true, 5), (2, true, 20), (3, true, 5), (4, true, 25), (5, true, 20), (6, true, 32), (7, true, 17), (8, true, 13), (9, true, 10), (10, true, 25), (11, true, 25), (12, true, 30), (13, true, 11), (14, true, 25), (15, true, 27), (16, true, 16), (17, true, 32), (18, true, 25), (19, true, 5), (20, true, 2), (21, true, 5), (22, true, 2), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 2), (27, true, 25), (28, true, 5), (29, true, 20), (30, true, 2), (31, true, 2), (32, true, 25), (33, true, 27), (34, true, 2), (35, true, 25), (36, true, 5), (37, true, 2)])
    (bcert := [(110, false, 25), (118, false, 25), (172, false, 25), (174, false, 9), (180, false, 25)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R189J133t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
