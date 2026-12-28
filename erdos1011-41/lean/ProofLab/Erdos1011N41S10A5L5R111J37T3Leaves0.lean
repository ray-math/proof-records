import ProofLab.Erdos1011N41S10A5L5R111J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J37t3_sparse0)
    (cert := [(0, true, 22), (1, true, 10), (2, true, 11), (3, true, 11), (4, true, 12), (5, true, 11), (6, true, 12), (7, true, 11), (8, true, 22), (9, true, 22), (10, true, 10), (11, true, 22), (12, true, 22), (13, true, 22), (14, true, 132), (15, true, 6), (16, true, 6), (17, true, 8), (18, true, 4), (19, true, 4), (20, true, 8), (21, true, 2), (22, true, 10), (23, true, 12), (24, true, 12), (25, true, 12), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 22), (33, true, 12), (34, true, 10), (35, true, 2), (36, true, 12), (37, true, 12), (38, true, 22), (39, true, 22), (40, true, 22), (41, true, 22), (42, true, 22), (43, true, 22), (44, true, 22), (45, true, 6), (46, true, 71), (47, true, 22), (48, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
