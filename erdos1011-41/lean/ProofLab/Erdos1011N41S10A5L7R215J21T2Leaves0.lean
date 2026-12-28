import ProofLab.Erdos1011N41S10A5L7R215J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R215J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 215 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 215 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R215J21t2_sparse0)
    (cert := [(0, true, 20), (1, true, 13), (2, true, 7), (3, true, 7), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 18), (8, true, 11), (9, true, 2), (10, true, 20), (11, true, 9), (12, true, 20), (13, true, 11), (14, true, 9), (15, true, 18), (16, true, 20), (17, true, 2), (18, true, 40), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 2), (28, true, 20), (29, true, 20), (30, true, 20), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 16), (36, true, 20), (37, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 16), (42, true, 14), (43, true, 20), (44, true, 12), (45, true, 2), (46, true, 28), (47, true, 20), (48, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R215J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
