import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse0)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (6, true, 21), (7, true, 21), (9, true, 21), (10, true, 21), (12, true, 21), (13, true, 91), (15, true, 30), (17, true, 30), (18, true, 21), (20, true, 9), (21, true, 30), (23, true, 30), (24, true, 30), (27, true, 142), (29, true, 30), (30, true, 9), (32, true, 21), (33, true, 30), (35, true, 30), (36, true, 30), (39, true, 9), (40, true, 21), (41, true, 30), (42, true, 30), (43, true, 30), (47, true, 15), (48, true, 3), (50, true, 12), (51, true, 6), (54, true, 3), (55, true, 21), (56, true, 21), (57, true, 9), (58, true, 30), (59, true, 21), (60, true, 21), (61, true, 21), (62, true, 21), (63, true, 7), (64, true, 21), (66, true, 30), (68, true, 142), (70, true, 21), (71, true, 21), (72, true, 21), (74, true, 14), (75, true, 21), (76, true, 14), (77, true, 21), (78, true, 21), (79, true, 21), (80, true, 21), (81, true, 7), (82, true, 21), (83, true, 21), (84, true, 9), (86, true, 142), (87, true, 142), (89, true, 30), (90, true, 26), (91, true, 21), (92, false, 142), (93, false, 142), (94, false, 142), (96, false, 271), (99, false, 717)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(26, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse0)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (8, true, 12), (9, true, 12), (11, true, 12), (12, true, 12), (13, true, 44), (14, true, 27), (16, true, 27), (19, true, 27), (22, true, 27), (23, true, 27), (25, true, 27), (26, true, 83), (28, true, 27), (31, true, 27), (34, true, 27), (35, true, 27), (37, true, 27), (38, true, 12), (39, true, 9), (40, true, 6), (41, true, 27), (42, true, 27), (44, true, 12), (45, true, 6), (46, true, 9), (49, true, 27), (51, true, 12), (52, true, 3), (53, true, 12), (56, true, 27), (58, true, 27), (60, true, 12), (61, true, 12), (62, true, 8), (64, true, 12), (65, true, 12), (67, true, 27), (69, true, 83), (71, true, 12), (72, true, 12), (73, true, 4), (74, true, 12), (75, true, 12), (76, true, 4), (77, true, 12), (78, true, 12), (79, true, 12), (80, true, 12), (81, true, 8), (83, true, 12), (84, true, 3), (85, true, 12), (86, true, 83), (88, true, 83), (89, true, 27), (90, true, 1), (91, true, 12), (92, false, 83), (93, false, 83), (94, false, 83), (96, false, 394), (99, true, 12), (100, false, 421)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
