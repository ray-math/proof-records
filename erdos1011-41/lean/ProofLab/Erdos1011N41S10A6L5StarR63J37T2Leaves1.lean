import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse1)
    (cert := [(0, true, 52), (1, true, 52), (2, true, 52), (3, true, 22), (4, true, 42), (5, true, 42), (6, true, 52), (7, true, 52), (9, true, 52), (10, true, 52), (11, true, 52), (12, true, 190), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (20, true, 252), (21, true, 10), (22, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (28, true, 10), (30, true, 10), (31, true, 10), (33, true, 10), (35, true, 10), (36, true, 10), (40, true, 10), (41, true, 10), (42, true, 30), (43, true, 10), (44, true, 10), (45, true, 52), (46, true, 36), (48, true, 52), (49, true, 52), (50, true, 10), (51, true, 252), (52, true, 52), (53, true, 52), (54, true, 52), (56, true, 16), (57, true, 52), (58, true, 18), (60, true, 52), (61, true, 52), (62, true, 52), (63, true, 52), (65, true, 34), (67, true, 10), (68, true, 252), (71, true, 52), (72, true, 32), (73, true, 52), (74, true, 52), (75, true, 12), (76, true, 52), (77, true, 10), (78, true, 111), (79, true, 52), (82, false, 252), (83, false, 252), (84, false, 252), (86, false, 908), (89, true, 52), (90, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse1)
    (cert := [(0, true, 52), (2, true, 52), (4, true, 46), (6, true, 52), (7, true, 52), (8, true, 52), (11, true, 52), (12, true, 210), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 22), (17, true, 22), (18, true, 6), (19, true, 16), (20, true, 284), (21, true, 22), (23, true, 22), (24, true, 22), (25, true, 22), (27, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 8), (33, true, 14), (34, true, 22), (36, true, 8), (37, true, 6), (38, true, 8), (39, true, 22), (41, true, 22), (42, true, 52), (43, true, 6), (44, true, 52), (47, true, 52), (48, true, 50), (49, true, 50), (50, true, 22), (51, true, 284), (52, true, 52), (53, true, 52), (54, true, 52), (55, true, 52), (56, true, 52), (59, true, 2), (60, true, 52), (61, true, 52), (62, true, 52), (63, true, 52), (64, true, 52), (66, true, 2), (67, true, 22), (68, true, 284), (69, true, 52), (70, true, 46), (71, true, 52), (73, true, 52), (74, true, 52), (76, true, 30), (77, true, 22), (78, true, 109), (79, true, 52), (80, true, 52), (81, true, 52), (82, false, 284), (83, false, 284), (84, false, 284), (86, false, 1124), (88, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
