import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse1)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 14), (16, true, 1), (17, true, 2), (20, true, 14), (22, true, 1), (23, true, 13), (25, true, 2), (27, true, 1), (28, true, 1), (30, true, 1), (31, true, 1), (32, true, 2), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 2), (41, true, 1), (42, true, 1), (44, true, 4), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (51, false, 13), (52, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse1)
    (cert := [(1, true, 1), (3, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 1), (21, true, 13), (22, true, 1), (24, true, 1), (26, true, 2), (28, true, 2), (29, true, 1), (30, true, 1), (33, true, 2), (34, true, 1), (35, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (43, true, 2), (45, true, 4), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (51, true, 1), (52, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
