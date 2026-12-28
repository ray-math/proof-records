import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse4)
    (cert := [(0, true, 4), (1, true, 4), (4, true, 2), (7, true, 4), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 2), (14, true, 4), (16, true, 2), (17, true, 2), (19, true, 4), (22, true, 4), (23, true, 2), (24, true, 4), (27, true, 4), (29, true, 4), (30, true, 4), (32, true, 4), (34, true, 4), (36, true, 4), (38, true, 4), (41, true, 4), (42, true, 10), (49, true, 4), (50, true, 2), (51, true, 4), (53, true, 2), (57, true, 4), (60, true, 4), (62, true, 2), (63, true, 4), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 4), (71, true, 2), (72, true, 2), (74, true, 1), (75, true, 4), (76, true, 4), (77, true, 4), (78, false, 6), (79, false, 6), (80, false, 6), (82, true, 4), (83, true, 4), (84, true, 4), (86, true, 4), (88, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse4)
    (cert := [(0, true, 15), (2, true, 15), (3, true, 15), (4, true, 15), (5, true, 15), (6, true, 15), (11, true, 15), (12, true, 15), (13, true, 45), (15, true, 2), (16, true, 2), (18, true, 2), (20, true, 15), (21, true, 15), (22, true, 15), (23, true, 15), (25, true, 2), (26, true, 2), (28, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 2), (39, true, 2), (40, true, 2), (43, true, 13), (44, true, 10), (45, true, 13), (46, true, 15), (47, true, 11), (48, true, 60), (51, true, 13), (52, true, 15), (53, true, 13), (54, true, 3), (55, true, 15), (56, true, 3), (58, true, 15), (59, true, 11), (60, true, 11), (61, true, 15), (64, true, 10), (65, true, 60), (68, true, 15), (69, true, 15), (70, true, 15), (71, true, 15), (73, true, 2), (74, true, 28), (76, true, 15), (78, false, 60), (79, false, 60), (80, false, 60), (82, true, 15), (83, true, 15), (84, true, 15), (86, true, 15), (88, true, 15), (89, false, 135)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
