import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse6)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 28), (7, true, 28), (8, true, 28), (9, true, 28), (10, true, 28), (11, true, 7), (12, true, 7), (13, true, 7), (14, true, 12), (15, true, 28), (16, true, 28), (17, true, 28), (18, true, 28), (19, true, 28), (20, true, 28), (21, true, 7), (22, true, 7), (23, true, 7), (24, true, 12), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 12), (29, true, 21), (30, true, 14), (31, true, 12), (32, true, 14), (33, true, 21), (34, true, 21), (35, true, 14), (36, true, 12), (37, true, 12), (38, true, 4), (39, true, 16), (40, true, 4), (41, true, 16), (42, true, 6), (43, true, 1), (44, true, 7), (45, true, 28), (46, true, 28), (48, true, 84), (49, true, 28), (50, true, 28), (51, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
