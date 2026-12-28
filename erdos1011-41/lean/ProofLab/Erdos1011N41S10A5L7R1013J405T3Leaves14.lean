import ProofLab.Erdos1011N41S10A5L7R1013J405T3Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse14)
    (cert := [(0, true, 295), (1, true, 210), (2, true, 70), (3, true, 210), (4, true, 225), (5, true, 70), (6, true, 140), (7, true, 140), (8, true, 70), (10, true, 146), (11, true, 137), (12, true, 137), (13, true, 140), (14, true, 140), (15, true, 140), (16, true, 140), (17, true, 140), (18, true, 15), (19, true, 15), (20, true, 70), (22, true, 15), (23, true, 15), (24, true, 70), (25, true, 85), (27, true, 70), (28, true, 15), (29, true, 15), (30, true, 70), (31, true, 15), (32, true, 15), (33, true, 70), (35, true, 85), (36, true, 70), (39, true, 15), (42, true, 280), (43, true, 15), (45, true, 70), (46, true, 15), (48, true, 70), (49, true, 40), (50, true, 35), (51, true, 10), (52, true, 70), (54, true, 225), (55, true, 225), (56, true, 730), (57, true, 140), (58, true, 220), (59, true, 140), (60, true, 61), (61, true, 207), (62, true, 152), (64, true, 15), (65, true, 15), (66, true, 15), (67, true, 70), (68, true, 70), (69, true, 70), (71, true, 70), (72, true, 52), (73, true, 55), (74, true, 277), (75, true, 15), (76, true, 280), (77, true, 15), (78, true, 210), (79, true, 15), (80, true, 15), (81, true, 15), (82, true, 15), (83, true, 15), (84, true, 15), (85, true, 15), (86, true, 70), (87, true, 85), (88, true, 70), (90, true, 85), (91, true, 85), (92, true, 15), (93, true, 55), (95, true, 85), (96, true, 70), (98, true, 15), (99, true, 15), (100, true, 15), (101, true, 15), (102, true, 15), (103, true, 15), (104, true, 15), (105, true, 15), (106, true, 15), (107, true, 70), (108, true, 85), (109, true, 70), (111, true, 85), (112, true, 85), (114, true, 70), (116, true, 85), (118, true, 70), (119, true, 15), (120, true, 15), (121, true, 15), (122, true, 15), (123, true, 15), (124, true, 15), (125, true, 15), (126, true, 15), (128, true, 70), (129, true, 85), (132, true, 70), (133, true, 85), (134, true, 15), (135, true, 55), (137, true, 15), (138, true, 140), (139, true, 280), (140, true, 280), (141, true, 280), (142, true, 280), (143, true, 280), (144, true, 15), (145, true, 295), (146, true, 295), (147, true, 210), (148, true, 70), (149, true, 15), (151, true, 450), (152, false, 220), (153, false, 730), (155, false, 15), (157, true, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse14)
    (cert := [(0, true, 70), (1, true, 50), (3, true, 50), (4, true, 50), (5, true, 20), (6, true, 35), (7, true, 35), (9, true, 20), (10, true, 37), (11, true, 34), (12, true, 34), (13, true, 35), (14, true, 35), (15, true, 35), (16, true, 35), (17, true, 35), (21, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (30, true, 20), (33, true, 20), (34, true, 20), (37, true, 10), (38, true, 10), (40, true, 50), (41, true, 20), (44, true, 20), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (53, true, 20), (54, true, 50), (55, true, 50), (56, true, 90), (57, true, 35), (58, true, 70), (59, true, 35), (60, true, 17), (61, true, 54), (62, true, 34), (63, true, 50), (67, true, 20), (68, true, 20), (70, true, 20), (71, true, 20), (72, true, 19), (73, true, 20), (74, true, 69), (76, true, 70), (86, true, 20), (87, true, 20), (89, true, 20), (90, true, 20), (91, true, 20), (93, true, 10), (94, true, 10), (95, true, 20), (97, true, 20), (107, true, 20), (108, true, 20), (109, true, 10), (110, true, 10), (111, true, 20), (113, true, 20), (114, true, 20), (115, true, 20), (117, true, 20), (127, true, 20), (129, true, 20), (130, true, 10), (131, true, 10), (133, true, 20), (136, true, 20), (138, true, 35), (139, true, 70), (140, true, 70), (141, true, 20), (142, true, 70), (143, true, 70), (144, true, 70), (145, true, 70), (146, true, 70), (147, true, 50), (148, true, 20), (151, true, 100), (152, false, 70), (153, false, 90), (156, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse14_subset r hr


end ProofLab.Erdos1011N41
