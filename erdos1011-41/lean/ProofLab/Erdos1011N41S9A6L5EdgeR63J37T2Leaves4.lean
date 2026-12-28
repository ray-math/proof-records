import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse4)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 21), (11, true, 14), (17, true, 7), (18, true, 7), (20, true, 7), (21, true, 8), (23, true, 14), (26, true, 14), (28, true, 21), (31, true, 7), (32, true, 7), (34, true, 7), (36, true, 8), (39, true, 7), (40, true, 7), (42, true, 7), (43, true, 2), (44, true, 6), (46, true, 7), (47, true, 7), (48, true, 7), (49, true, 6), (50, true, 2), (52, true, 7), (53, true, 14), (55, true, 14), (56, true, 7), (57, true, 8), (58, true, 8), (59, true, 2), (60, true, 6), (61, true, 14), (63, true, 4), (64, true, 3), (67, true, 14), (68, true, 14), (71, true, 35), (74, true, 14), (75, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse4)
    (cert := [(0, true, 32), (2, true, 28), (3, true, 32), (4, true, 28), (5, true, 32), (6, true, 32), (7, true, 32), (8, true, 68), (9, true, 32), (10, true, 32), (11, true, 32), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 7), (18, true, 7), (19, true, 4), (20, true, 7), (21, true, 16), (22, true, 4), (23, true, 28), (24, true, 64), (25, true, 4), (26, true, 28), (27, true, 28), (28, true, 32), (29, true, 36), (30, true, 4), (31, true, 7), (32, true, 7), (33, true, 4), (35, true, 15), (36, true, 16), (37, true, 4), (38, true, 7), (40, true, 7), (41, true, 4), (42, true, 7), (43, true, 4), (44, true, 12), (45, true, 4), (46, true, 21), (47, true, 14), (49, true, 12), (50, true, 4), (51, true, 14), (52, true, 21), (54, true, 4), (55, true, 10), (56, true, 25), (57, true, 16), (58, true, 16), (59, true, 4), (60, true, 12), (61, true, 28), (62, true, 4), (63, true, 7), (65, true, 1), (66, true, 6), (67, true, 28), (68, true, 28), (69, true, 4), (71, true, 88), (72, false, 36), (73, true, 64), (74, true, 28), (75, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
