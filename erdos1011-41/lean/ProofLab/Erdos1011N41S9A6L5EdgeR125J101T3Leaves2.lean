import ProofLab.Erdos1011N41S9A6L5EdgeR125J101T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R125J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 3 ++ [⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 125 101 3 ++ [⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R125J101t3_sparse2)
    (cert := [(0, true, 336), (1, true, 280), (2, true, 336), (3, true, 200), (4, true, 280), (5, true, 336), (6, true, 336), (7, true, 336), (8, true, 336), (9, true, 336), (10, true, 336), (11, true, 56), (12, true, 56), (13, true, 56), (14, true, 56), (15, true, 189), (16, true, 42), (17, true, 147), (18, true, 56), (19, true, 56), (20, true, 80), (21, true, 56), (22, true, 280), (23, true, 336), (24, true, 336), (25, true, 56), (26, true, 7), (27, true, 182), (28, true, 105), (29, true, 84), (30, true, 56), (31, true, 56), (32, true, 80), (33, true, 56), (34, true, 91), (35, true, 98), (36, true, 56), (37, true, 280), (38, true, 189), (39, true, 189), (40, true, 133), (41, true, 336), (42, true, 80), (43, true, 56), (44, true, 80), (45, true, 56), (46, true, 80), (47, true, 80), (48, true, 80), (49, true, 120), (50, true, 120), (51, true, 120), (52, true, 56), (53, true, 31), (54, true, 18), (55, true, 91), (56, true, 280), (57, true, 280), (58, true, 80), (59, true, 280), (60, true, 56), (61, true, 952)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R125J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
