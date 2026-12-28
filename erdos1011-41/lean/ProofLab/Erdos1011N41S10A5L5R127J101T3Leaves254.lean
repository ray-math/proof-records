import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse254

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf508 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse254)
    (cert := [(0, true, 21), (3, true, 21), (4, true, 13), (5, true, 21), (6, true, 21), (7, true, 8), (8, true, 21), (9, true, 21), (10, true, 16), (11, true, 5), (12, true, 21), (13, true, 21), (14, true, 21), (15, true, 21), (16, true, 21), (28, true, 4), (39, true, 1), (40, true, 3), (44, true, 42), (45, true, 21), (46, true, 21), (47, true, 42), (51, true, 4), (56, true, 4), (60, true, 1), (61, true, 2), (62, true, 1), (63, true, 4), (65, true, 21), (75, true, 4), (79, true, 126), (83, true, 42), (84, true, 42), (87, true, 4), (92, true, 4), (98, true, 4), (100, true, 4), (103, true, 42), (105, true, 21), (106, true, 21), (107, true, 21), (108, true, 21), (110, true, 4), (115, true, 4), (120, true, 4), (124, true, 4), (126, true, 47), (128, true, 37), (130, true, 4), (135, true, 84), (138, true, 21), (139, true, 21), (140, true, 84), (141, true, 42), (144, true, 4), (146, true, 4), (150, true, 4), (151, true, 4), (155, true, 4), (158, true, 4), (159, true, 17), (160, true, 21), (161, true, 21), (162, true, 21), (163, true, 21), (164, true, 21), (165, true, 21), (167, true, 21), (168, true, 21), (170, false, 210), (171, true, 21), (172, true, 21), (173, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse254_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf509 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse254)
    (cert := [(0, true, 2772), (1, true, 792), (2, true, 792), (5, true, 198), (12, true, 2574), (13, true, 2574), (14, true, 2574), (17, true, 198), (18, true, 198), (19, true, 198), (20, true, 198), (21, true, 198), (22, true, 198), (23, true, 198), (24, true, 198), (25, true, 198), (26, true, 198), (27, true, 2106), (29, true, 198), (30, true, 198), (31, true, 198), (32, true, 198), (33, true, 198), (34, true, 198), (35, true, 198), (36, true, 198), (37, true, 198), (38, true, 198), (39, true, 936), (40, true, 1170), (41, true, 198), (42, true, 198), (43, true, 198), (44, true, 2574), (45, true, 2574), (47, true, 2574), (48, true, 198), (49, true, 468), (50, true, 1638), (52, true, 198), (53, true, 198), (54, true, 198), (55, true, 2106), (57, true, 198), (58, true, 198), (59, true, 198), (61, true, 1404), (62, true, 702), (63, true, 2106), (64, true, 198), (65, true, 2574), (66, true, 19872), (67, true, 198), (68, true, 198), (69, true, 198), (70, true, 198), (71, true, 198), (72, true, 198), (73, true, 198), (74, true, 2106), (76, true, 198), (77, true, 198), (78, true, 198), (80, true, 2574), (81, true, 858), (82, true, 1716), (84, true, 2574), (85, true, 198), (86, true, 2106), (88, true, 198), (89, true, 198), (90, true, 198), (91, true, 2106), (93, true, 198), (94, true, 198), (95, true, 198), (96, true, 234), (97, true, 1872), (99, true, 2106), (101, true, 198), (102, true, 1144), (104, true, 1430), (105, true, 1144), (106, true, 1430), (107, true, 1188), (108, true, 1386), (109, true, 198), (111, true, 2106), (112, true, 198), (113, true, 198), (114, true, 198), (116, true, 2106), (117, true, 198), (118, true, 198), (119, true, 198), (121, true, 702), (122, true, 1404), (123, true, 2106), (125, true, 198), (126, true, 286), (127, true, 1716), (128, true, 2860), (129, true, 286), (131, true, 2106), (132, true, 2002), (133, true, 286), (134, true, 2860), (136, true, 88), (137, true, 2662), (140, true, 5148), (141, true, 2574), (142, true, 198), (143, true, 2106), (145, true, 2106), (147, true, 198), (148, true, 468), (149, true, 468), (150, true, 1170), (152, true, 2106), (153, true, 198), (154, true, 234), (156, true, 1872), (157, true, 819), (158, true, 468), (160, true, 1980), (161, true, 1980), (162, true, 2772), (163, true, 2772), (164, true, 2772), (165, true, 2574), (166, true, 198), (167, true, 2574), (168, true, 2574), (170, false, 14652), (171, true, 2574), (172, true, 2574), (174, false, 19872)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse254_subset r hr


end ProofLab.Erdos1011N41
