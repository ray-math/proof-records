import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse276

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf552 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse276)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 3), (6, true, 3), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 2), (16, true, 3), (17, true, 11), (18, true, 5), (20, true, 5), (22, true, 5), (24, true, 5), (26, true, 11), (30, true, 3), (31, true, 5), (32, true, 3), (33, true, 3), (34, true, 5), (35, true, 5), (36, true, 11), (37, true, 5), (38, true, 1), (39, true, 3), (40, true, 1), (42, true, 11), (44, true, 5), (46, true, 11), (47, true, 4), (48, true, 1), (49, true, 6), (52, true, 88), (53, true, 6), (56, true, 19), (57, true, 1), (58, true, 4), (59, true, 5), (60, true, 5), (62, true, 5), (63, true, 11), (64, true, 3), (65, true, 5), (66, true, 3), (67, true, 3), (68, true, 5), (69, true, 5), (70, true, 11), (71, true, 5), (72, true, 5), (73, true, 11), (74, true, 4), (75, true, 1), (76, true, 11), (77, true, 11), (78, true, 3), (79, true, 5), (81, true, 3), (82, true, 3), (83, true, 5), (85, true, 5), (86, true, 11), (88, true, 5), (90, true, 5), (91, true, 11), (93, true, 5), (94, true, 11), (97, true, 11), (99, true, 5), (101, true, 6), (102, true, 3), (103, true, 5), (104, true, 11), (105, true, 3), (107, true, 3), (108, true, 3), (109, true, 3), (110, true, 3), (111, true, 3), (113, true, 5), (114, true, 11), (115, true, 11), (116, true, 5), (118, true, 11), (119, true, 11), (120, true, 11), (121, true, 2), (122, true, 1), (124, true, 6), (125, true, 6), (126, true, 1), (127, true, 6), (130, false, 88), (131, false, 19), (132, true, 6), (134, false, 125), (135, false, 115)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse276_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf553 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse276)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (16, true, 4), (17, true, 14), (19, true, 4), (21, true, 4), (23, true, 4), (24, true, 2), (25, true, 2), (27, true, 6), (28, true, 8), (29, true, 5), (31, true, 4), (32, true, 5), (33, true, 5), (34, true, 4), (35, true, 4), (36, true, 14), (37, true, 4), (39, true, 4), (41, true, 14), (43, true, 4), (45, true, 14), (47, true, 10), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 124), (53, true, 10), (54, true, 5), (55, true, 5), (56, true, 24), (58, true, 4), (59, true, 4), (61, true, 4), (62, true, 4), (63, true, 14), (64, true, 5), (65, true, 4), (66, true, 5), (67, true, 5), (68, true, 4), (69, true, 4), (70, true, 14), (71, true, 4), (72, true, 4), (73, true, 14), (74, true, 4), (76, true, 14), (77, true, 14), (78, true, 5), (80, true, 4), (81, true, 5), (82, true, 5), (84, true, 4), (85, true, 4), (87, true, 14), (89, true, 4), (90, true, 4), (92, true, 14), (93, true, 4), (95, true, 12), (96, true, 2), (97, true, 14), (98, true, 4), (100, true, 5), (101, true, 5), (102, true, 5), (103, true, 4), (104, true, 14), (106, true, 5), (107, true, 5), (108, true, 5), (109, true, 5), (110, true, 5), (112, true, 5), (113, true, 4), (114, true, 14), (115, true, 14), (116, true, 4), (117, true, 14), (119, true, 14), (120, true, 14), (122, true, 4), (123, true, 1), (124, true, 10), (125, true, 10), (126, true, 6), (127, true, 10), (129, false, 2), (130, false, 124), (131, false, 24), (132, true, 20), (134, false, 190), (135, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse276_subset r hr


end ProofLab.Erdos1011N41
