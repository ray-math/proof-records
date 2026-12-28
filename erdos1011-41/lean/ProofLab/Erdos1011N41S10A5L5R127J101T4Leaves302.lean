import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse302

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf604 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse302)
    (cert := [(0, true, 42), (2, true, 42), (4, true, 42), (6, true, 42), (7, true, 42), (8, true, 42), (9, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (15, true, 4), (17, true, 4), (18, true, 42), (19, true, 4), (21, true, 4), (22, true, 4), (24, true, 4), (25, true, 8), (27, true, 38), (28, true, 21), (30, true, 4), (33, true, 21), (34, true, 21), (36, true, 4), (37, true, 2), (39, true, 2), (40, true, 18), (41, true, 28), (42, true, 4), (44, true, 4), (46, true, 32), (47, true, 14), (49, true, 4), (51, true, 30), (53, true, 16), (54, true, 46), (57, true, 112), (58, true, 404), (59, true, 42), (60, true, 42), (61, true, 42), (62, true, 84), (63, true, 4), (65, true, 42), (66, true, 124), (68, true, 4), (70, true, 4), (71, true, 4), (72, true, 46), (75, true, 21), (77, true, 4), (78, true, 21), (80, true, 21), (81, true, 42), (85, true, 4), (86, true, 4), (87, true, 46), (88, true, 4), (89, true, 4), (91, true, 46), (93, true, 4), (95, true, 46), (96, true, 46), (98, true, 21), (100, true, 4), (101, true, 21), (103, true, 21), (104, true, 42), (105, true, 42), (106, true, 4), (107, true, 4), (109, true, 46), (110, true, 4), (111, true, 4), (114, true, 46), (115, true, 4), (116, true, 46), (118, true, 46), (119, true, 4), (120, true, 42), (122, true, 21), (123, true, 4), (125, true, 46), (126, true, 21), (129, true, 42), (130, true, 21), (131, true, 21), (133, true, 21), (134, true, 4), (136, true, 46), (137, true, 46), (138, true, 4), (139, true, 46), (141, true, 46), (143, true, 46), (144, true, 4), (145, true, 17), (146, true, 42), (147, true, 38), (148, true, 42), (149, true, 42), (150, true, 42), (152, false, 112), (153, false, 404), (155, true, 42), (156, false, 124), (159, false, 42), (160, true, 168), (161, true, 42), (162, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse302_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf605 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse302)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (5, true, 42), (6, true, 42), (8, true, 42), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 40), (18, true, 4), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 12), (26, true, 32), (29, true, 21), (31, true, 2), (32, true, 21), (34, true, 21), (35, true, 2), (38, true, 2), (40, true, 18), (41, true, 26), (43, true, 2), (45, true, 2), (47, true, 6), (48, true, 38), (50, true, 2), (51, true, 36), (52, true, 8), (55, true, 8), (56, true, 36), (57, true, 234), (58, true, 100), (63, true, 2), (64, true, 42), (65, true, 42), (66, true, 280), (67, true, 2), (69, true, 2), (71, true, 2), (73, true, 44), (74, true, 21), (76, true, 2), (78, true, 21), (79, true, 21), (82, true, 42), (83, true, 42), (84, true, 42), (85, true, 2), (86, true, 2), (87, true, 44), (88, true, 2), (90, true, 2), (92, true, 44), (93, true, 2), (94, true, 44), (97, true, 44), (99, true, 21), (100, true, 2), (102, true, 21), (103, true, 21), (106, true, 2), (107, true, 2), (108, true, 44), (110, true, 2), (112, true, 2), (113, true, 44), (115, true, 2), (117, true, 44), (118, true, 44), (119, true, 2), (120, true, 21), (121, true, 42), (123, true, 2), (124, true, 44), (127, true, 42), (128, true, 21), (131, true, 21), (132, true, 42), (135, true, 2), (136, true, 44), (137, true, 44), (138, true, 2), (140, true, 44), (142, true, 44), (143, true, 44), (144, true, 2), (145, true, 19), (146, true, 42), (147, true, 42), (148, true, 42), (149, true, 40), (150, true, 42), (152, false, 234), (153, false, 100), (155, true, 84), (156, false, 280), (159, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse302_subset r hr


end ProofLab.Erdos1011N41
