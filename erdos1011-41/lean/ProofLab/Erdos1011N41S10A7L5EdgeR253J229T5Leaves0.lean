import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R253J229t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 253 229 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R253J229t5_sparse0)
    (cert := [(0, true, 50), (1, true, 80), (2, true, 80), (3, true, 80), (4, true, 80), (5, true, 80), (6, true, 80), (7, true, 80), (8, true, 80), (9, true, 80), (10, true, 80), (11, true, 80), (12, true, 80), (13, true, 80), (14, true, 80), (15, true, 80), (16, true, 80), (17, true, 80), (18, true, 48), (19, true, 16), (20, true, 16), (21, true, 30), (22, true, 80), (23, true, 48), (24, true, 32), (25, true, 20), (26, true, 10), (27, true, 64), (28, true, 16), (29, true, 64), (30, true, 16), (31, true, 80), (32, true, 80), (33, true, 16), (34, true, 96), (35, true, 80), (36, true, 30), (37, true, 30), (38, true, 30), (39, true, 30), (40, true, 30), (41, true, 30), (42, true, 50), (43, true, 50), (44, true, 10), (45, true, 15), (46, true, 25), (47, true, 30), (48, true, 80), (49, true, 80), (50, true, 80), (51, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R253J229t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
