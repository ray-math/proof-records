import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩, ⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse8)
    (cert := [(0, true, 12), (1, true, 10), (2, true, 12), (3, true, 10), (4, true, 10), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 2), (29, true, 10), (30, true, 2), (31, true, 2), (32, true, 10), (33, true, 2), (34, true, 10), (35, true, 10), (36, true, 12), (37, true, 12), (38, true, 2), (39, true, 12), (40, true, 5), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 2), (48, true, 58), (49, true, 10), (50, true, 20), (51, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
