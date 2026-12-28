import ProofLab.Erdos1011N41S9A5L5R63J37T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(421, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse8)
    (cert := [(1, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 24), (10, true, 36), (13, true, 1), (15, true, 1), (16, true, 1), (20, true, 24), (21, true, 24), (23, true, 12), (24, true, 264), (28, true, 24), (29, true, 24), (31, true, 24), (32, true, 24), (33, true, 24), (34, true, 1), (36, true, 1), (37, true, 1), (40, true, 60), (41, true, 1), (43, true, 1), (44, true, 1), (47, true, 60), (49, true, 23), (50, true, 24), (51, true, 8), (53, true, 6), (55, true, 60), (56, true, 22), (57, true, 24), (59, true, 15), (60, true, 22), (61, true, 24), (63, true, 15), (67, true, 24), (68, true, 24), (69, true, 12), (71, true, 60), (72, true, 1), (74, true, 29), (75, true, 24), (76, true, 24), (80, false, 264), (83, true, 24), (84, true, 24), (85, true, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R63J37t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 63 37 3 ++ [⟨[(342, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R63J37t3_sparse8)
    (cert := [(0, true, 33), (2, true, 33), (3, true, 33), (4, true, 33), (5, true, 33), (9, true, 33), (10, true, 77), (11, true, 1), (12, true, 1), (14, true, 1), (17, true, 1), (18, true, 1), (19, true, 31), (20, true, 32), (21, true, 31), (22, true, 17), (24, true, 450), (25, true, 33), (26, true, 33), (27, true, 33), (30, true, 1), (35, true, 1), (38, true, 1), (39, true, 1), (40, true, 111), (42, true, 1), (45, true, 1), (46, true, 1), (47, true, 111), (48, true, 1), (49, true, 33), (50, true, 33), (52, true, 33), (53, true, 11), (54, true, 1), (55, true, 111), (56, true, 33), (57, true, 33), (58, true, 33), (59, true, 11), (60, true, 33), (61, true, 33), (62, true, 33), (64, true, 11), (65, true, 1), (66, true, 33), (68, true, 13), (69, true, 32), (70, true, 33), (71, true, 111), (73, true, 1), (74, true, 54), (75, true, 33), (76, true, 33), (80, false, 450), (82, true, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R63J37t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
