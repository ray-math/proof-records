import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse275

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf550 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse275)
    (cert := [(0, true, 1), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 1), (9, true, 1), (11, true, 1), (13, true, 1), (15, true, 1), (18, true, 3), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 1), (27, true, 1), (28, true, 1), (30, true, 1), (31, true, 1), (33, true, 1), (35, true, 1), (36, true, 2), (39, true, 1), (41, true, 1), (42, true, 1), (46, true, 3), (49, true, 1), (52, true, 3), (54, true, 3), (56, true, 6), (57, true, 17), (59, true, 35), (60, true, 1), (61, true, 2), (62, true, 19), (63, true, 1), (65, true, 1), (66, true, 1), (67, true, 3), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 15), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 3), (80, true, 17), (82, true, 1), (83, true, 1), (84, true, 3), (85, true, 1), (86, true, 3), (87, true, 3), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 3), (95, true, 1), (96, true, 1), (97, true, 3), (98, true, 1), (99, true, 3), (100, true, 3), (101, true, 1), (102, true, 1), (103, true, 2), (105, true, 1), (106, true, 3), (107, true, 1), (109, true, 2), (111, true, 1), (112, true, 2), (114, true, 1), (115, true, 3), (116, true, 3), (117, true, 1), (119, true, 3), (120, true, 3), (121, true, 3), (122, true, 1), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (130, false, 6), (131, false, 17), (132, false, 35), (136, true, 23), (138, true, 21), (139, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse275_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf551 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse275)
    (cert := [(0, true, 13), (1, true, 14), (2, true, 7), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 7), (8, true, 1), (9, true, 1), (10, true, 1), (12, true, 1), (14, true, 1), (16, true, 10), (17, true, 5), (19, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (26, true, 15), (27, true, 7), (29, true, 1), (30, true, 7), (32, true, 7), (34, true, 1), (35, true, 1), (37, true, 10), (38, true, 5), (40, true, 1), (43, true, 1), (44, true, 13), (45, true, 1), (47, true, 1), (48, true, 1), (50, true, 1), (51, true, 14), (53, true, 14), (55, true, 1), (56, true, 6), (57, true, 65), (58, true, 14), (59, true, 131), (60, true, 1), (61, true, 21), (62, true, 21), (63, true, 1), (64, true, 7), (65, true, 1), (66, true, 1), (67, true, 15), (68, true, 7), (69, true, 1), (70, true, 7), (71, true, 21), (72, true, 21), (73, true, 21), (74, true, 21), (75, true, 7), (76, true, 7), (77, true, 1), (78, true, 1), (79, true, 15), (81, true, 21), (82, true, 1), (83, true, 1), (84, true, 15), (85, true, 1), (86, true, 15), (87, true, 15), (88, true, 7), (89, true, 1), (90, true, 7), (91, true, 7), (92, true, 1), (93, true, 1), (94, true, 15), (95, true, 1), (96, true, 1), (97, true, 15), (98, true, 1), (99, true, 15), (100, true, 15), (101, true, 1), (102, true, 14), (104, true, 7), (105, true, 1), (106, true, 15), (107, true, 14), (108, true, 7), (110, true, 7), (111, true, 7), (113, true, 7), (114, true, 1), (115, true, 15), (116, true, 15), (118, true, 1), (119, true, 15), (120, true, 15), (121, true, 15), (122, true, 1), (123, true, 6), (124, true, 14), (125, true, 14), (126, true, 14), (127, true, 14), (128, true, 14), (130, false, 6), (131, false, 65), (132, false, 131), (135, true, 7), (136, true, 91), (137, true, 14), (138, true, 42), (139, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse275_subset r hr


end ProofLab.Erdos1011N41
