import ProofLab.Erdos1011N41S10A5L5R111J97T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J97t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 97 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 97 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J97t3_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (2, true, 44), (3, true, 44), (4, true, 44), (5, true, 44), (6, true, 44), (7, true, 44), (8, true, 44), (9, true, 44), (10, true, 198), (11, true, 32), (12, true, 12), (13, true, 8), (14, true, 12), (15, true, 4), (16, true, 28), (17, true, 12), (18, true, 4), (19, true, 16), (20, true, 20), (21, true, 12), (22, true, 32), (23, true, 44), (24, true, 44), (25, true, 44), (26, true, 44), (27, true, 44), (28, true, 22), (29, true, 44), (30, true, 44), (31, true, 44), (32, true, 44), (33, true, 22), (34, true, 44), (35, true, 32), (36, true, 32), (37, true, 12), (38, true, 20), (39, true, 32), (40, true, 32), (41, true, 32), (42, true, 89), (43, true, 44), (44, true, 44), (45, true, 44), (46, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J97t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
