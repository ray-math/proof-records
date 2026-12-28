import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse3)
    (cert := [(0, true, 36), (1, true, 36), (2, true, 36), (5, true, 36), (6, true, 36), (7, true, 36), (14, true, 36), (15, true, 156), (16, true, 11), (17, true, 11), (18, true, 11), (20, true, 11), (25, true, 11), (26, true, 11), (27, true, 203), (30, true, 11), (31, true, 11), (33, true, 3), (34, true, 8), (39, true, 11), (40, true, 11), (41, true, 11), (43, true, 11), (48, true, 11), (49, true, 6), (50, true, 5), (53, true, 11), (58, true, 11), (59, true, 11), (60, true, 11), (61, true, 36), (62, true, 36), (63, true, 36), (64, true, 36), (65, true, 24), (66, true, 24), (67, true, 11), (68, true, 203), (72, true, 36), (73, true, 36), (74, true, 36), (75, true, 36), (76, true, 36), (78, true, 12), (79, true, 36), (80, true, 36), (81, true, 36), (82, true, 36), (83, true, 36), (85, true, 12), (87, true, 11), (88, true, 203), (91, true, 36), (92, true, 25), (93, true, 36), (95, true, 36), (96, true, 36), (97, true, 9), (98, true, 25), (101, true, 11), (102, true, 85), (104, true, 36), (105, true, 36), (106, false, 203), (107, false, 203), (108, false, 203), (110, true, 36), (111, true, 36), (112, false, 755)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R63J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(6, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R63J37t2_sparse3)
    (cert := [(3, true, 44), (4, true, 84), (6, true, 84), (8, true, 84), (9, true, 80), (10, true, 40), (11, true, 84), (12, true, 84), (13, true, 84), (14, true, 84), (15, true, 22), (19, true, 88), (21, true, 4), (22, true, 84), (23, true, 4), (24, true, 84), (28, true, 22), (29, true, 84), (32, true, 88), (35, true, 12), (36, true, 76), (37, true, 4), (38, true, 84), (42, true, 88), (44, true, 42), (45, true, 46), (46, true, 84), (47, true, 4), (51, true, 4), (52, true, 84), (54, true, 80), (55, true, 8), (56, true, 76), (57, true, 12), (61, true, 194), (69, true, 18), (70, true, 4), (71, true, 84), (72, true, 72), (73, true, 84), (77, true, 38), (84, true, 84), (85, true, 72), (86, true, 38), (89, true, 22), (90, true, 84), (94, true, 44), (96, true, 62), (99, true, 35), (100, true, 18), (103, true, 84), (104, true, 84), (105, true, 84), (106, false, 106), (107, false, 106), (108, false, 106), (110, true, 84), (111, true, 84), (112, true, 84), (114, false, 626)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R63J37t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
