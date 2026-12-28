import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse145

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf290 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse145)
    (cert := [(1, true, 16), (2, true, 16), (4, true, 87), (5, true, 7), (6, true, 87), (7, true, 16), (8, true, 16), (9, true, 7), (10, true, 16), (11, true, 16), (12, true, 14), (13, true, 2), (15, true, 2), (17, true, 16), (19, true, 16), (20, true, 16), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 4), (31, true, 14), (33, true, 181), (34, true, 197), (36, true, 16), (37, true, 16), (38, true, 87), (39, true, 2), (40, true, 87), (41, true, 16), (42, true, 16), (43, true, 16), (45, true, 16), (46, true, 71), (50, true, 16), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 18), (58, true, 16), (60, true, 16), (62, true, 16), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 2), (68, true, 18), (69, true, 32), (72, true, 2), (73, true, 32), (76, true, 16), (79, true, 16), (80, true, 16), (81, true, 16), (83, true, 2), (84, true, 2), (85, true, 18), (86, true, 2), (88, true, 2), (89, true, 18), (90, true, 18), (91, true, 2), (92, true, 6), (94, true, 16), (95, true, 197), (96, true, 16), (97, true, 16), (98, true, 16), (99, false, 181), (102, true, 197), (103, true, 16), (104, true, 103), (105, false, 18), (106, false, 2), (109, true, 87), (110, true, 32), (111, false, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse145_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf291 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse145)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (14, true, 2), (16, true, 2), (18, true, 1), (19, true, 1), (21, true, 1), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 2), (32, true, 4), (33, true, 38), (34, true, 56), (35, true, 2), (36, true, 2), (37, true, 2), (39, true, 2), (40, true, 18), (41, true, 2), (44, true, 1), (45, true, 1), (47, true, 2), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 16), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (57, true, 4), (59, true, 1), (61, true, 1), (62, true, 1), (63, true, 2), (64, true, 2), (65, true, 1), (66, true, 1), (67, true, 2), (68, true, 4), (70, true, 1), (71, true, 2), (72, true, 2), (74, true, 2), (75, true, 1), (77, true, 2), (78, true, 1), (82, true, 2), (84, true, 2), (85, true, 4), (86, true, 1), (87, true, 1), (88, true, 2), (89, true, 4), (90, true, 4), (93, true, 1), (94, true, 2), (95, true, 40), (96, true, 2), (97, true, 2), (99, false, 38), (102, true, 56), (103, true, 4), (104, true, 2), (105, false, 4), (106, false, 2), (109, true, 18), (110, true, 2), (111, true, 4), (112, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse145_subset r hr


end ProofLab.Erdos1011N41
