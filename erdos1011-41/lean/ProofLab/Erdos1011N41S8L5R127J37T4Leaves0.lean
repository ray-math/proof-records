import ProofLab.Erdos1011N41S8L5R127J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t4_sparse0)
    (cert := [(0, true, 60), (1, true, 30), (2, true, 26), (3, true, 58), (4, true, 76), (5, true, 10), (6, true, 96), (7, true, 86), (8, true, 48), (9, true, 192), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 86), (16, true, 86), (17, true, 10), (18, true, 38), (19, true, 96), (20, true, 38), (21, true, 86), (22, true, 96), (23, true, 96), (24, true, 10), (25, true, 86), (26, true, 10), (27, true, 38), (28, true, 10), (29, true, 38), (30, true, 10), (31, true, 28), (32, true, 10), (33, true, 38), (34, true, 38), (35, true, 10), (36, true, 26), (37, true, 66), (38, true, 76), (39, true, 10), (40, true, 19), (41, true, 120), (42, true, 86), (43, true, 20), (44, true, 86), (45, true, 10)])
    (bcert := [(230, false, 72), (236, false, 72), (244, false, 62), (292, false, 72)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
