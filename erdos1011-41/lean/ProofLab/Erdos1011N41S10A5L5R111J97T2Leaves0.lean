import ProofLab.Erdos1011N41S10A5L5R111J97T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J97t2_sparse0)
    (cert := [(0, true, 22), (1, true, 12), (2, true, 10), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 10), (8, true, 22), (9, true, 22), (10, true, 12), (11, true, 22), (12, true, 22), (13, true, 6), (14, true, 10), (15, true, 6), (16, true, 4), (17, true, 6), (18, true, 22), (19, true, 22), (20, true, 2), (21, true, 14), (22, true, 6), (23, true, 2), (24, true, 8), (25, true, 22), (26, true, 22), (27, true, 10), (28, true, 6), (29, true, 16), (30, true, 22), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 12), (36, true, 10), (37, true, 22), (38, true, 16), (39, true, 16), (40, true, 16), (41, true, 16), (42, true, 16), (43, true, 8), (44, true, 3), (45, true, 22), (46, true, 22), (47, true, 22), (48, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
