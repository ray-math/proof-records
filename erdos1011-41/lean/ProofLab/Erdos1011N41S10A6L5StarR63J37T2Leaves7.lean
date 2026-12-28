import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(19, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse7)
    (cert := [(0, true, 10), (2, true, 10), (4, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (14, true, 4), (15, true, 6), (17, true, 6), (18, true, 2), (19, true, 4), (22, true, 6), (24, true, 10), (28, true, 6), (30, true, 6), (32, true, 2), (33, true, 4), (36, true, 6), (37, true, 2), (38, true, 4), (41, true, 6), (43, true, 6), (44, true, 6), (46, true, 6), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 10), (55, true, 8), (56, true, 8), (60, true, 8), (61, true, 4), (62, true, 4), (67, true, 6), (68, true, 4), (70, true, 10), (72, true, 1), (73, true, 4), (76, true, 10), (78, false, 10), (79, false, 10), (80, false, 10), (82, true, 10), (83, true, 10), (84, true, 10), (86, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 10), (93, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse7)
    (cert := [(0, true, 84), (1, true, 84), (3, true, 66), (5, true, 84), (6, true, 4), (7, true, 18), (9, true, 84), (10, true, 84), (11, true, 84), (12, true, 62), (16, true, 80), (19, true, 8), (20, true, 34), (21, true, 38), (23, true, 80), (24, true, 22), (25, true, 84), (26, true, 40), (27, true, 80), (29, true, 76), (31, true, 4), (34, true, 80), (35, true, 80), (39, true, 80), (40, true, 80), (42, true, 80), (45, true, 80), (46, true, 80), (47, true, 226), (53, true, 80), (54, true, 66), (55, true, 84), (56, true, 50), (57, true, 4), (58, true, 4), (59, true, 84), (60, true, 4), (61, true, 84), (62, true, 4), (63, true, 46), (64, true, 84), (65, true, 4), (66, true, 18), (67, true, 44), (68, true, 84), (69, true, 62), (71, true, 84), (72, true, 40), (74, true, 33), (75, true, 84), (76, true, 84), (77, true, 84), (78, false, 146), (79, false, 146), (80, false, 146), (82, true, 84), (83, true, 84), (84, true, 84), (86, true, 84), (87, true, 84), (88, false, 550)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
