import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse277

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf554 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse277)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 10), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 2), (26, true, 2), (27, true, 14), (29, true, 5), (30, true, 4), (32, true, 5), (33, true, 5), (35, true, 4), (36, true, 4), (37, true, 14), (39, true, 4), (40, true, 4), (41, true, 14), (43, true, 4), (44, true, 14), (46, true, 4), (47, true, 10), (48, true, 2), (49, true, 124), (50, true, 10), (51, true, 5), (52, true, 5), (53, true, 24), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 14), (61, true, 5), (62, true, 4), (63, true, 5), (65, true, 5), (66, true, 4), (67, true, 4), (68, true, 14), (69, true, 4), (70, true, 4), (72, true, 14), (74, true, 4), (75, true, 12), (76, true, 2), (77, true, 14), (81, true, 5), (82, true, 4), (84, true, 5), (85, true, 5), (87, true, 4), (88, true, 4), (89, true, 14), (91, true, 4), (92, true, 4), (93, true, 14), (95, true, 4), (96, true, 14), (99, true, 14), (100, true, 4), (101, true, 5), (102, true, 5), (103, true, 5), (104, true, 4), (105, true, 14), (107, true, 10), (109, true, 5), (114, true, 5), (115, true, 5), (117, true, 5), (119, true, 4), (120, true, 14), (122, true, 14), (124, true, 4), (125, true, 14), (127, true, 14), (130, true, 14), (134, true, 4), (135, true, 1), (138, true, 10), (139, true, 10), (140, true, 6), (141, true, 10), (143, false, 2), (144, false, 124), (145, false, 24), (146, true, 20), (148, true, 10), (149, false, 190)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse277_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf555 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse277)
    (cert := [(4, true, 20), (6, true, 20), (7, true, 7), (8, true, 20), (9, true, 13), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (20, true, 7), (28, true, 7), (29, true, 20), (31, true, 20), (33, true, 4), (34, true, 16), (38, true, 7), (42, true, 7), (45, true, 7), (47, true, 7), (50, true, 20), (51, true, 20), (58, true, 3), (59, true, 4), (60, true, 20), (63, true, 20), (64, true, 20), (68, true, 7), (71, true, 6), (73, true, 1), (75, true, 7), (78, true, 2), (79, true, 5), (80, true, 20), (83, true, 12), (84, true, 8), (85, true, 4), (86, true, 16), (90, true, 7), (94, true, 7), (97, true, 7), (98, true, 6), (99, true, 1), (101, true, 40), (106, true, 7), (108, true, 8), (110, true, 8), (111, true, 24), (112, true, 20), (113, true, 4), (115, true, 20), (116, true, 24), (118, true, 20), (121, true, 7), (123, true, 7), (126, true, 7), (127, true, 2), (128, true, 5), (129, true, 6), (131, true, 1), (132, true, 7), (133, true, 3), (136, true, 20), (137, true, 20), (138, true, 13), (139, true, 20), (140, true, 20), (141, true, 20), (146, true, 40), (148, true, 20), (149, true, 20), (150, false, 153)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse277_subset r hr


end ProofLab.Erdos1011N41
