import ProofLab.Erdos1011N41S8L7R215J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R215J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 215 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R215J149t2_sparse0)
    (cert := [(0, true, 26), (1, true, 18), (2, true, 12), (3, true, 20), (4, true, 6), (5, true, 6), (6, true, 12), (7, true, 18), (8, true, 8), (9, true, 2), (10, true, 26), (11, true, 12), (12, true, 18), (13, true, 4), (14, true, 4), (15, true, 18), (16, true, 6), (17, true, 12), (18, true, 6), (19, true, 12), (20, true, 6), (21, true, 6), (22, true, 2), (23, true, 6), (24, true, 8), (25, true, 9), (26, true, 18), (27, true, 26), (28, true, 26), (29, true, 12), (30, true, 14), (31, true, 6), (32, true, 6), (33, true, 14), (34, true, 8), (35, true, 6)])
    (bcert := [(110, false, 6), (172, false, 6), (1132, false, 14), (1133, false, 14), (1134, false, 14), (1196, false, 14), (1198, false, 14), (1260, false, 14), (1261, false, 14), (1262, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R215J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
