import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t5_sparse0)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 35), (12, true, 35), (13, true, 35), (14, true, 30), (15, true, 35), (16, true, 35), (17, true, 35), (18, true, 30), (19, true, 42), (20, true, 42), (21, true, 21), (22, true, 42), (23, true, 42), (24, true, 21), (25, true, 7), (26, true, 77), (27, true, 35), (28, true, 35), (29, true, 35), (30, true, 70), (31, true, 30), (32, true, 30), (33, true, 30), (34, true, 30), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 70), (39, true, 30), (40, true, 5), (41, true, 70), (42, true, 70), (43, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
