import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t4_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 4 ++ [⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse9)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 1), (20, true, 2), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 3), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 3), (33, true, 8), (34, true, 4), (35, true, 4), (36, true, 8), (37, true, 8), (38, true, 4), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 1), (44, true, 8), (45, true, 2), (46, true, 3), (47, true, 1), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 24), (53, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t4_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
