import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse303

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf606 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse303)
    (cert := [(0, true, 60), (1, true, 60), (2, true, 60), (3, true, 60), (4, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 50), (20, true, 16), (27, true, 16), (28, true, 60), (29, true, 30), (30, true, 20), (32, true, 60), (33, true, 10), (34, true, 40), (35, true, 60), (36, true, 50), (39, true, 16), (45, true, 16), (49, true, 16), (50, true, 4), (52, true, 12), (54, true, 16), (56, true, 60), (58, true, 60), (60, true, 60), (65, true, 16), (66, true, 1290), (69, true, 110), (72, true, 110), (74, true, 110), (79, true, 12), (80, true, 4), (84, true, 16), (86, true, 16), (89, true, 16), (90, true, 30), (91, true, 60), (92, true, 20), (94, true, 50), (95, true, 60), (97, true, 10), (98, true, 60), (99, true, 40), (103, true, 16), (107, true, 4), (108, true, 12), (112, true, 16), (114, true, 16), (116, true, 220), (119, true, 8), (120, true, 8), (125, true, 220), (127, true, 110), (130, true, 220), (132, true, 60), (133, true, 50), (135, true, 16), (138, true, 16), (140, true, 16), (142, true, 16), (144, true, 16), (147, true, 16), (148, true, 39), (151, true, 60), (153, true, 60), (154, true, 60), (155, true, 60), (158, false, 16), (160, true, 60), (163, true, 120), (167, false, 1290)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse303_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf607 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse303)
    (cert := [(0, true, 78), (1, true, 78), (3, true, 72), (5, true, 78), (6, true, 6), (7, true, 50), (8, true, 28), (9, true, 78), (11, true, 78), (14, true, 65), (15, true, 65), (16, true, 39), (17, true, 26), (18, true, 65), (19, true, 65), (20, true, 143), (21, true, 65), (22, true, 13), (23, true, 52), (24, true, 65), (25, true, 65), (26, true, 143), (29, true, 50), (31, true, 65), (33, true, 50), (35, true, 28), (36, true, 22), (37, true, 65), (38, true, 65), (40, true, 143), (41, true, 39), (42, true, 26), (43, true, 65), (44, true, 13), (45, true, 78), (46, true, 52), (47, true, 65), (48, true, 143), (51, true, 143), (53, true, 611), (54, true, 1807), (55, true, 65), (56, true, 78), (57, true, 78), (58, true, 28), (59, true, 78), (60, true, 1315), (61, true, 806), (62, true, 65), (63, true, 65), (64, true, 65), (65, true, 143), (67, true, 1055), (68, true, 50), (70, true, 65), (71, true, 50), (73, true, 50), (75, true, 977), (76, true, 65), (77, true, 65), (78, true, 143), (81, true, 65), (82, true, 65), (83, true, 143), (85, true, 65), (87, true, 143), (88, true, 143), (90, true, 6), (92, true, 44), (93, true, 65), (96, true, 50), (99, true, 50), (100, true, 260), (101, true, 65), (102, true, 65), (104, true, 143), (105, true, 65), (106, true, 65), (109, true, 143), (110, true, 65), (111, true, 143), (113, true, 143), (115, true, 65), (117, true, 128), (118, true, 65), (121, true, 143), (122, true, 28), (123, true, 28), (124, true, 72), (126, true, 22), (128, true, 56), (129, true, 6), (131, true, 66), (132, true, 22), (134, true, 65), (136, true, 143), (137, true, 143), (139, true, 65), (141, true, 143), (143, true, 143), (145, true, 143), (146, true, 11), (149, true, 15), (150, true, 13), (151, true, 78), (152, true, 13), (153, true, 78), (154, true, 78), (155, true, 78), (157, false, 611), (158, false, 1807), (160, true, 156), (161, false, 806), (163, true, 1421), (164, false, 977), (165, false, 260), (167, true, 1055)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse303_subset r hr


end ProofLab.Erdos1011N41
