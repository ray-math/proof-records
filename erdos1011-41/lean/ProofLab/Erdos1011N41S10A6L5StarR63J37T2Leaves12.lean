import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse12)
    (cert := [(1, true, 9), (2, true, 9), (3, true, 9), (4, true, 5), (5, true, 9), (6, true, 9), (9, true, 9), (10, true, 1), (15, true, 10), (17, true, 3), (18, true, 7), (19, true, 9), (20, true, 1), (22, true, 1), (23, true, 9), (24, true, 10), (27, true, 2), (28, true, 8), (29, true, 9), (30, true, 1), (31, true, 4), (33, true, 6), (34, true, 7), (35, true, 3), (36, true, 9), (37, true, 1), (38, true, 10), (40, true, 9), (41, true, 1), (42, true, 9), (44, true, 1), (45, true, 20), (49, true, 6), (50, true, 4), (51, true, 9), (52, true, 6), (53, true, 5), (57, true, 9), (58, true, 8), (59, true, 3), (60, true, 9), (61, true, 1), (62, true, 2), (64, true, 8), (65, true, 5), (67, true, 9), (68, true, 9), (69, true, 9), (70, false, 10), (71, false, 10), (72, false, 10), (74, true, 9), (75, true, 9), (76, true, 9), (77, true, 9), (78, true, 9), (80, true, 9), (81, true, 9), (82, true, 9), (83, false, 59)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse12)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (6, true, 10), (7, true, 4), (8, true, 2), (9, true, 10), (11, true, 10), (12, true, 4), (13, true, 4), (14, true, 6), (16, true, 6), (17, true, 6), (19, true, 6), (21, true, 6), (23, true, 4), (25, true, 2), (26, true, 4), (27, true, 6), (29, true, 6), (32, true, 6), (34, true, 4), (35, true, 2), (36, true, 6), (39, true, 6), (40, true, 6), (42, true, 2), (43, true, 4), (46, true, 8), (47, true, 4), (48, true, 4), (50, true, 10), (51, true, 8), (52, true, 8), (54, true, 4), (55, true, 8), (56, true, 4), (60, true, 10), (62, true, 8), (63, true, 2), (65, true, 1), (66, true, 4), (68, true, 10), (69, true, 10), (70, false, 10), (71, false, 10), (72, false, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse12_subset r hr


end ProofLab.Erdos1011N41
