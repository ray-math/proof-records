import ProofLab.Erdos1011N41S10A5L7R63J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R63J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 63 21 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 63 21 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R63J21t3_sparse0)
    (cert := [(0, true, 10), (1, true, 22), (2, true, 8), (3, true, 4), (4, true, 22), (5, true, 10), (6, true, 12), (7, true, 12), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 14), (13, true, 18), (14, true, 132), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 6), (20, true, 6), (21, true, 2), (22, true, 10), (23, true, 10), (24, true, 2), (25, true, 12), (26, true, 12), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 10), (35, true, 2), (36, true, 22), (37, true, 22), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 22), (42, true, 22), (43, true, 8), (44, true, 4), (45, true, 6), (46, true, 71), (47, true, 22), (48, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R63J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
