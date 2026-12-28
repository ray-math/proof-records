import ProofLab.Erdos1011N41S10A5L5R125J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R125J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 125 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R125J37t4_sparse0)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 21), (4, true, 21), (5, true, 21), (6, true, 21), (7, true, 91), (8, true, 12), (9, true, 6), (10, true, 12), (11, true, 9), (12, true, 21), (13, true, 12), (14, true, 6), (15, true, 12), (16, true, 15), (17, true, 15), (18, true, 14), (19, true, 14), (20, true, 21), (21, true, 21), (22, true, 21), (23, true, 21), (24, true, 21), (25, true, 7), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 21), (30, true, 21), (31, true, 9), (32, true, 21), (33, true, 9), (34, true, 21), (35, true, 9), (36, true, 7), (37, true, 21), (38, true, 21), (39, true, 21), (40, true, 21), (41, true, 21), (42, true, 15), (43, true, 41), (44, true, 21), (45, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R125J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
