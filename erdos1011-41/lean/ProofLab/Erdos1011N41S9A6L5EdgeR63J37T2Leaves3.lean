import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse3)
    (cert := [(0, true, 28), (1, true, 28), (3, true, 28), (4, true, 28), (5, true, 28), (6, true, 14), (7, true, 28), (8, true, 28), (9, true, 28), (11, true, 28), (12, true, 28), (13, true, 28), (14, true, 28), (15, true, 28), (16, true, 28), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 6), (24, true, 98), (26, true, 28), (29, true, 14), (30, true, 14), (31, true, 14), (32, true, 6), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 6), (40, true, 28), (41, true, 14), (42, true, 6), (46, true, 42), (47, true, 14), (48, true, 28), (50, true, 6), (52, true, 6), (55, true, 10), (56, true, 16), (58, true, 8), (59, true, 3), (60, true, 11), (62, true, 28), (63, true, 28), (65, true, 28), (67, false, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse3)
    (cert := [(1, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (9, true, 4), (10, true, 6), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (20, true, 4), (21, true, 4), (22, true, 2), (23, true, 56), (25, true, 2), (26, true, 4), (27, true, 2), (28, true, 2), (33, true, 10), (38, true, 10), (39, true, 4), (40, true, 4), (41, true, 2), (43, true, 10), (44, true, 4), (45, true, 4), (46, true, 2), (47, true, 4), (48, true, 4), (49, true, 2), (51, true, 10), (52, true, 4), (53, true, 2), (54, true, 4), (57, true, 20), (61, true, 5), (62, true, 4), (63, true, 4), (65, true, 8), (67, true, 2), (68, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
