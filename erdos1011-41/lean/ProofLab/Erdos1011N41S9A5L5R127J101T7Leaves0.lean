import ProofLab.Erdos1011N41S9A5L5R127J101T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t7_sparse0)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 10), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 10), (12, true, 30), (13, true, 15), (14, true, 15), (15, true, 15), (16, true, 30), (17, true, 10), (18, true, 24), (19, true, 24), (20, true, 7), (21, true, 15), (22, true, 15), (23, true, 25), (24, true, 30), (25, true, 24), (26, true, 24), (27, true, 7), (28, true, 9), (29, true, 39), (30, true, 30), (31, true, 10), (32, true, 30), (33, true, 10), (34, true, 30), (35, true, 10), (36, true, 10), (37, true, 30), (38, true, 15), (39, true, 5), (40, true, 30), (41, true, 30), (42, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
