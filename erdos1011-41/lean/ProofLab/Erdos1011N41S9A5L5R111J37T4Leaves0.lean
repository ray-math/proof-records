import ProofLab.Erdos1011N41S9A5L5R111J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R111J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 111 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R111J37t4_sparse0)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 36), (7, true, 36), (8, true, 36), (9, true, 16), (10, true, 36), (11, true, 46), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 4), (17, true, 16), (18, true, 20), (19, true, 36), (20, true, 12), (21, true, 18), (22, true, 36), (23, true, 36), (24, true, 36), (25, true, 10), (26, true, 10), (27, true, 36), (28, true, 36), (29, true, 20), (30, true, 36), (31, true, 18), (32, true, 16), (33, true, 16), (34, true, 16), (35, true, 20), (36, true, 21), (37, true, 36), (38, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R111J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
