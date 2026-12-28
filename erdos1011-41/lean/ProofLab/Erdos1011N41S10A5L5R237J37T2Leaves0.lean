import ProofLab.Erdos1011N41S10A5L5R237J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R237J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 237 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 237 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R237J37t2_sparse0)
    (cert := [(0, true, 32), (1, true, 30), (2, true, 32), (3, true, 32), (4, true, 2), (5, true, 2), (6, true, 32), (7, true, 32), (8, true, 32), (9, true, 6), (10, true, 30), (11, true, 32), (12, true, 32), (13, true, 30), (14, true, 20), (15, true, 6), (16, true, 20), (17, true, 6), (18, true, 26), (19, true, 26), (20, true, 26), (21, true, 32), (22, true, 30), (23, true, 32), (24, true, 30), (25, true, 26), (26, true, 2), (27, true, 32), (28, true, 2), (29, true, 26), (30, true, 26), (31, true, 32), (32, true, 12), (33, true, 6), (34, true, 6), (35, true, 32), (36, true, 26), (37, true, 26), (38, true, 32), (39, true, 12), (40, true, 6), (41, true, 32), (42, true, 6), (43, true, 13), (44, true, 18), (45, true, 32), (46, true, 32), (47, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R237J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
