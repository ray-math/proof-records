import ProofLab.Erdos1011N41S10A5L7R251J137T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R251J137t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 251 137 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 251 137 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R251J137t3_sparse0)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 22), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 27), (7, true, 27), (8, true, 27), (9, true, 27), (10, true, 27), (11, true, 27), (12, true, 43), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 4), (22, true, 22), (23, true, 22), (24, true, 27), (25, true, 5), (26, true, 22), (27, true, 17), (28, true, 27), (29, true, 9), (30, true, 5), (31, true, 23), (32, true, 22), (33, true, 22), (34, true, 8), (35, true, 5), (36, true, 27), (37, true, 27), (38, true, 11), (39, true, 27), (40, true, 27), (41, true, 16), (42, true, 5), (43, true, 30), (44, true, 27), (45, true, 27), (46, true, 27), (47, true, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R251J137t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
