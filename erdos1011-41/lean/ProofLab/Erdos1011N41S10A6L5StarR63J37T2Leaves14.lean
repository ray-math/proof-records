import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse14)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (4, true, 6), (5, true, 22), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 112), (13, true, 10), (15, true, 10), (18, true, 10), (19, true, 10), (21, true, 10), (24, true, 10), (25, true, 148), (27, true, 10), (29, true, 10), (30, true, 10), (32, true, 10), (34, true, 10), (37, true, 10), (39, true, 10), (41, true, 10), (43, true, 10), (45, true, 10), (46, true, 6), (47, true, 4), (49, true, 10), (50, true, 10), (53, true, 26), (54, true, 20), (55, true, 4), (56, true, 26), (58, true, 26), (59, true, 26), (60, true, 10), (61, true, 6), (63, true, 4), (64, true, 148), (66, true, 26), (67, true, 26), (68, true, 26), (69, true, 26), (72, true, 18), (73, true, 16), (74, true, 26), (75, true, 26), (76, true, 26), (77, true, 26), (78, true, 26), (79, true, 8), (82, true, 10), (84, true, 148), (87, true, 26), (88, true, 12), (89, true, 26), (90, true, 16), (91, true, 26), (92, true, 26), (93, true, 16), (94, true, 10), (95, true, 59), (97, true, 26), (98, true, 26), (99, false, 148), (100, false, 148), (101, false, 148), (102, true, 26), (103, false, 544)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse14)
    (cert := [(0, true, 52), (3, true, 52), (5, true, 14), (6, true, 52), (7, true, 52), (8, true, 52), (11, true, 52), (12, true, 238), (14, true, 18), (16, true, 18), (17, true, 18), (20, true, 18), (22, true, 18), (23, true, 18), (26, true, 308), (28, true, 18), (29, true, 18), (31, true, 18), (33, true, 18), (35, true, 2), (36, true, 16), (37, true, 16), (38, true, 2), (40, true, 18), (42, true, 18), (44, true, 18), (45, true, 18), (46, true, 18), (48, true, 18), (51, true, 18), (52, true, 52), (54, true, 52), (55, true, 38), (56, true, 44), (57, true, 52), (59, true, 52), (62, true, 18), (65, true, 308), (66, true, 52), (67, true, 52), (68, true, 52), (69, true, 52), (70, true, 8), (71, true, 52), (73, true, 22), (74, true, 52), (75, true, 52), (76, true, 52), (77, true, 52), (80, true, 52), (81, true, 30), (83, true, 18), (85, true, 308), (86, true, 34), (87, true, 32), (88, true, 52), (90, true, 52), (91, true, 52), (92, true, 52), (93, true, 34), (94, true, 18), (95, true, 127), (96, true, 52), (98, true, 52), (99, false, 308), (100, false, 308), (101, false, 308), (102, true, 52), (103, true, 52), (104, false, 1104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse14_subset r hr


end ProofLab.Erdos1011N41
