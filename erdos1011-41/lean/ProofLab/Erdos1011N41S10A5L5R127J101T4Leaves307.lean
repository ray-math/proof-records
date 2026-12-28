import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse307

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf614 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse307)
    (cert := [(0, true, 4), (1, true, 42), (3, true, 38), (4, true, 38), (5, true, 42), (6, true, 42), (8, true, 42), (9, true, 4), (11, true, 4), (13, true, 4), (14, true, 4), (17, true, 4), (18, true, 30), (20, true, 16), (21, true, 4), (22, true, 4), (23, true, 4), (25, true, 4), (26, true, 10), (27, true, 2), (28, true, 34), (29, true, 21), (31, true, 4), (33, true, 21), (35, true, 21), (37, true, 4), (38, true, 4), (40, true, 42), (41, true, 4), (42, true, 4), (46, true, 4), (47, true, 16), (48, true, 30), (51, true, 4), (53, true, 22), (54, true, 24), (56, true, 4), (57, true, 42), (58, true, 162), (59, true, 320), (60, true, 42), (61, true, 42), (63, true, 42), (68, true, 4), (69, true, 42), (70, true, 42), (71, true, 42), (72, true, 42), (73, true, 158), (75, true, 4), (77, true, 4), (78, true, 4), (79, true, 46), (81, true, 21), (84, true, 4), (85, true, 21), (87, true, 21), (88, true, 4), (89, true, 4), (90, true, 46), (91, true, 4), (93, true, 4), (95, true, 46), (97, true, 4), (99, true, 46), (100, true, 46), (103, true, 21), (104, true, 4), (105, true, 21), (107, true, 21), (108, true, 4), (109, true, 4), (111, true, 46), (112, true, 4), (114, true, 4), (117, true, 46), (118, true, 4), (119, true, 46), (122, true, 46), (123, true, 4), (124, true, 21), (125, true, 21), (126, true, 21), (127, true, 4), (128, true, 46), (130, true, 21), (131, true, 42), (132, true, 21), (133, true, 42), (136, true, 4), (137, true, 46), (138, true, 46), (139, true, 4), (140, true, 46), (142, true, 46), (144, true, 46), (145, true, 4), (146, true, 17), (148, true, 42), (149, true, 42), (151, true, 42), (152, true, 42), (154, false, 162), (155, false, 320), (156, true, 42), (157, true, 84), (158, false, 158), (159, true, 84), (162, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse307_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf615 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse307)
    (cert := [(2, true, 42), (3, true, 42), (4, true, 42), (6, true, 42), (7, true, 42), (8, true, 42), (10, true, 4), (12, true, 4), (13, true, 4), (15, true, 4), (16, true, 4), (19, true, 36), (20, true, 10), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (26, true, 4), (27, true, 42), (30, true, 21), (32, true, 4), (33, true, 21), (34, true, 21), (36, true, 4), (38, true, 4), (39, true, 30), (41, true, 16), (43, true, 4), (44, true, 2), (45, true, 2), (48, true, 8), (49, true, 38), (50, true, 4), (52, true, 34), (53, true, 12), (55, true, 8), (57, true, 38), (58, true, 216), (59, true, 116), (60, true, 42), (62, true, 42), (64, true, 42), (65, true, 42), (66, true, 42), (67, true, 4), (70, true, 42), (73, true, 308), (74, true, 4), (76, true, 4), (78, true, 4), (80, true, 46), (82, true, 21), (83, true, 4), (86, true, 21), (87, true, 21), (88, true, 4), (89, true, 4), (90, true, 46), (92, true, 4), (94, true, 4), (96, true, 46), (97, true, 4), (98, true, 46), (101, true, 46), (102, true, 21), (104, true, 4), (106, true, 21), (107, true, 21), (108, true, 4), (109, true, 4), (110, true, 46), (113, true, 4), (115, true, 4), (116, true, 46), (118, true, 4), (120, true, 46), (121, true, 46), (123, true, 4), (124, true, 42), (125, true, 21), (127, true, 4), (128, true, 46), (129, true, 21), (130, true, 42), (133, true, 42), (134, true, 21), (135, true, 4), (137, true, 46), (138, true, 46), (139, true, 4), (141, true, 46), (143, true, 46), (144, true, 46), (145, true, 4), (146, true, 17), (147, true, 42), (149, true, 42), (150, true, 42), (151, true, 38), (152, true, 42), (154, false, 216), (155, false, 116), (157, true, 42), (158, false, 308), (159, true, 84), (161, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse307_subset r hr


end ProofLab.Erdos1011N41
