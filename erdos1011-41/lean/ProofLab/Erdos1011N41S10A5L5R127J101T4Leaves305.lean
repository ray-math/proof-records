import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse305

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf610 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse305)
    (cert := [(0, true, 42), (1, true, 42), (3, true, 42), (5, true, 42), (6, true, 42), (9, true, 42), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 40), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 12), (25, true, 32), (28, true, 21), (30, true, 2), (31, true, 21), (34, true, 21), (36, true, 2), (37, true, 2), (38, true, 18), (39, true, 26), (40, true, 2), (41, true, 2), (42, true, 6), (43, true, 38), (44, true, 2), (45, true, 36), (46, true, 8), (49, true, 8), (50, true, 36), (51, true, 192), (52, true, 100), (54, true, 2), (55, true, 42), (56, true, 42), (58, true, 42), (59, true, 42), (60, true, 280), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 44), (67, true, 21), (69, true, 2), (70, true, 21), (72, true, 21), (74, true, 42), (75, true, 42), (76, true, 2), (77, true, 2), (78, true, 44), (81, true, 2), (82, true, 2), (83, true, 44), (85, true, 2), (86, true, 44), (89, true, 44), (90, true, 21), (93, true, 2), (96, true, 21), (99, true, 21), (100, true, 2), (101, true, 2), (103, true, 44), (104, true, 2), (105, true, 2), (107, true, 44), (109, true, 2), (111, true, 44), (112, true, 44), (114, true, 2), (115, true, 42), (116, true, 21), (118, true, 2), (120, true, 44), (122, true, 42), (123, true, 21), (126, true, 42), (127, true, 21), (130, true, 2), (132, true, 44), (133, true, 44), (135, true, 2), (137, true, 44), (139, true, 44), (141, true, 44), (144, true, 2), (145, true, 19), (146, true, 42), (147, true, 42), (148, true, 42), (149, true, 40), (150, true, 42), (152, false, 192), (153, false, 100), (155, true, 84), (156, false, 280), (158, true, 84), (159, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse305_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf611 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse305)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (6, true, 60), (7, true, 60), (8, true, 60), (9, true, 60), (10, true, 60), (11, true, 50), (18, true, 16), (26, true, 16), (27, true, 60), (28, true, 30), (29, true, 20), (31, true, 60), (32, true, 10), (33, true, 40), (34, true, 60), (35, true, 50), (39, true, 16), (42, true, 16), (47, true, 16), (48, true, 4), (49, true, 12), (52, true, 16), (53, true, 60), (57, true, 60), (64, true, 16), (66, true, 1350), (68, true, 110), (71, true, 110), (73, true, 110), (79, true, 12), (80, true, 4), (84, true, 16), (87, true, 16), (88, true, 16), (90, true, 30), (91, true, 60), (92, true, 20), (94, true, 50), (95, true, 60), (97, true, 10), (98, true, 60), (99, true, 40), (102, true, 16), (106, true, 4), (108, true, 12), (110, true, 16), (113, true, 16), (117, true, 220), (119, true, 8), (121, true, 8), (124, true, 220), (125, true, 110), (128, true, 220), (129, true, 110), (131, true, 16), (134, true, 16), (136, true, 16), (138, true, 16), (140, true, 16), (142, true, 16), (143, true, 39), (146, true, 60), (148, true, 60), (149, true, 60), (150, true, 60), (153, false, 16), (155, true, 60), (157, true, 60), (162, false, 1350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse305_subset r hr


end ProofLab.Erdos1011N41
