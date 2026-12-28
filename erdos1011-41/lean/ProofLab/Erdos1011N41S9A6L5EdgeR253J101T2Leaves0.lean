import ProofLab.Erdos1011N41S9A6L5EdgeR253J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 253 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 253 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R253J101t2_sparse0)
    (cert := [(0, true, 5), (1, true, 20), (2, true, 15), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 24), (19, true, 2), (20, true, 24), (21, true, 10), (22, true, 10), (23, true, 30), (24, true, 10), (25, true, 20), (26, true, 20), (27, true, 10), (28, true, 24), (29, true, 2), (30, true, 24), (31, true, 14), (32, true, 34), (33, true, 20), (34, true, 5), (35, true, 5), (36, true, 10), (37, true, 10), (38, true, 20), (39, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
