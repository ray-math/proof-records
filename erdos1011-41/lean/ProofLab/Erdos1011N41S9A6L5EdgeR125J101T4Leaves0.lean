import ProofLab.Erdos1011N41S9A6L5EdgeR125J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t4_sparse0)
    (cert := [(0, true, 112), (1, true, 64), (2, true, 112), (3, true, 112), (4, true, 112), (5, true, 112), (6, true, 112), (7, true, 112), (8, true, 112), (9, true, 112), (10, true, 112), (11, true, 28), (12, true, 70), (13, true, 98), (14, true, 16), (15, true, 32), (16, true, 84), (17, true, 14), (18, true, 14), (19, true, 84), (20, true, 48), (21, true, 98), (22, true, 56), (23, true, 112), (24, true, 42), (25, true, 98), (26, true, 56), (27, true, 14), (28, true, 28), (29, true, 112), (30, true, 32), (31, true, 16), (32, true, 48), (33, true, 48), (34, true, 48), (35, true, 48), (36, true, 112), (37, true, 48), (38, true, 17), (39, true, 25), (40, true, 14), (41, true, 112), (42, true, 112), (43, true, 48), (44, true, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
