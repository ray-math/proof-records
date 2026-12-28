import ProofLab.Erdos1011N41S10A5L5R253J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 37 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 37 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J37t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 1), (6, true, 4), (7, true, 3), (8, true, 1), (9, true, 3), (10, true, 3), (11, true, 4), (12, true, 1), (13, true, 3), (14, true, 3), (15, true, 20), (16, true, 7), (17, true, 3), (18, true, 7), (19, true, 7), (20, true, 4), (21, true, 1), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 7), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 7), (33, true, 3), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 3), (38, true, 7), (39, true, 7), (40, true, 12), (41, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
