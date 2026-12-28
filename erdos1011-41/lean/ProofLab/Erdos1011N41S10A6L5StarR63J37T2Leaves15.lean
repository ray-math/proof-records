import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse15)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (11, true, 18), (12, true, 84), (13, true, 5), (14, true, 5), (15, true, 5), (17, true, 5), (22, true, 5), (23, true, 5), (24, true, 107), (27, true, 5), (28, true, 5), (31, true, 3), (32, true, 2), (37, true, 5), (38, true, 1), (39, true, 4), (40, true, 5), (42, true, 5), (47, true, 5), (48, true, 5), (50, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 18), (59, true, 18), (61, true, 18), (62, true, 6), (63, true, 18), (64, true, 6), (65, true, 18), (66, true, 5), (67, true, 107), (70, true, 18), (71, true, 18), (72, true, 18), (73, true, 18), (74, true, 18), (75, true, 12), (76, true, 18), (77, true, 18), (78, true, 18), (79, true, 18), (81, true, 18), (82, true, 12), (83, true, 5), (84, true, 107), (87, true, 18), (88, true, 13), (89, true, 18), (90, true, 18), (91, true, 18), (92, true, 8), (93, true, 14), (96, true, 5), (97, true, 46), (99, true, 18), (100, true, 18), (101, false, 107), (102, false, 107), (103, false, 107), (104, true, 18), (105, true, 18), (106, true, 18), (107, false, 371)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse15)
    (cert := [(0, true, 84), (3, true, 84), (5, true, 80), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 84), (10, true, 84), (11, true, 84), (12, true, 22), (16, true, 88), (18, true, 50), (19, true, 38), (20, true, 8), (21, true, 80), (25, true, 66), (26, true, 40), (29, true, 4), (30, true, 84), (33, true, 4), (34, true, 84), (35, true, 4), (36, true, 84), (41, true, 88), (43, true, 84), (44, true, 4), (45, true, 84), (46, true, 4), (49, true, 88), (51, true, 84), (52, true, 4), (53, true, 4), (54, true, 84), (60, true, 194), (68, true, 22), (69, true, 84), (72, true, 84), (73, true, 80), (75, true, 30), (76, true, 84), (77, true, 76), (80, true, 34), (85, true, 62), (86, true, 44), (87, true, 4), (90, true, 18), (93, true, 84), (94, true, 35), (95, true, 18), (98, true, 84), (99, true, 84), (100, true, 84), (101, false, 106), (102, false, 106), (103, false, 106), (104, true, 84), (105, true, 84), (106, true, 84), (107, true, 84), (108, false, 626)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse15_subset r hr


end ProofLab.Erdos1011N41
