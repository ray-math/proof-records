import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse10)
    (cert := [(0, true, 15), (2, true, 15), (3, true, 15), (4, true, 15), (5, true, 15), (10, true, 15), (11, true, 15), (12, true, 45), (14, true, 3), (15, true, 1), (16, true, 4), (18, true, 4), (21, true, 15), (22, true, 15), (23, true, 15), (24, true, 15), (27, true, 4), (28, true, 4), (31, true, 4), (34, true, 4), (36, true, 4), (41, true, 4), (44, true, 4), (45, true, 4), (48, true, 4), (51, true, 15), (52, true, 12), (53, true, 11), (54, true, 15), (55, true, 11), (56, true, 60), (59, true, 11), (60, true, 15), (61, true, 3), (62, true, 5), (63, true, 15), (64, true, 15), (66, true, 15), (67, true, 3), (68, true, 15), (69, true, 11), (70, true, 6), (72, true, 14), (73, true, 60), (76, true, 15), (77, true, 15), (78, true, 15), (80, true, 15), (82, true, 4), (83, true, 26), (84, true, 15), (86, true, 15), (87, false, 60), (88, false, 60), (89, false, 60), (91, true, 15), (92, true, 15), (93, true, 15), (94, true, 15), (95, false, 135)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse10)
    (cert := [(0, true, 30), (1, true, 30), (6, true, 30), (7, true, 30), (8, true, 26), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 4), (13, true, 34), (16, true, 20), (17, true, 14), (19, true, 16), (20, true, 18), (24, true, 22), (25, true, 12), (26, true, 34), (29, true, 30), (30, true, 4), (31, true, 18), (32, true, 16), (33, true, 34), (35, true, 2), (37, true, 2), (38, true, 30), (39, true, 30), (40, true, 4), (42, true, 30), (43, true, 4), (46, true, 28), (47, true, 6), (49, true, 30), (50, true, 4), (51, true, 68), (57, true, 30), (58, true, 4), (59, true, 28), (61, true, 10), (65, true, 30), (67, true, 12), (68, true, 26), (71, true, 30), (74, true, 8), (75, true, 26), (79, true, 30), (80, true, 4), (81, true, 17), (84, true, 30), (85, true, 30), (86, true, 30), (87, false, 34), (88, false, 34), (89, false, 34), (91, true, 30), (92, true, 30), (93, true, 30), (94, true, 30), (95, true, 30), (97, false, 200)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse10_subset r hr


end ProofLab.Erdos1011N41
