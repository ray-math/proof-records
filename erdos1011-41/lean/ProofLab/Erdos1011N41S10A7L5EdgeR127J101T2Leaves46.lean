import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Sparse46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse46)
    (cert := [(0, true, 34), (2, true, 37), (3, true, 33), (4, true, 30), (7, true, 37), (8, true, 37), (9, true, 37), (10, true, 37), (11, true, 37), (12, true, 37), (13, true, 67), (14, true, 37), (15, true, 37), (16, true, 247), (17, true, 4), (18, true, 3), (19, true, 4), (20, true, 3), (21, true, 4), (22, true, 3), (24, true, 4), (25, true, 3), (26, true, 4), (27, true, 3), (28, true, 4), (29, true, 3), (31, true, 4), (32, true, 3), (33, true, 4), (34, true, 3), (36, true, 4), (37, true, 3), (39, true, 4), (40, true, 3), (42, true, 4), (43, true, 3), (45, true, 15), (47, true, 15), (49, true, 4), (50, true, 15), (51, true, 3), (53, true, 4), (54, true, 3), (56, true, 4), (57, true, 3), (59, true, 30), (60, true, 4), (61, true, 3), (63, true, 4), (64, true, 3), (65, true, 34), (66, true, 3), (67, true, 33), (68, true, 30), (69, true, 4), (70, true, 34), (71, true, 12), (72, true, 3), (73, true, 4), (75, true, 3), (76, true, 33), (78, true, 15), (80, true, 240), (82, true, 15), (83, true, 4), (84, true, 15), (85, true, 3), (86, true, 4), (87, true, 3), (88, true, 4), (89, true, 3), (91, true, 30), (92, true, 4), (93, true, 3), (94, true, 3), (95, true, 15), (97, true, 210), (100, true, 15), (101, true, 4), (103, true, 15), (104, true, 3), (106, true, 4), (107, true, 3), (109, true, 4), (110, true, 3), (112, true, 30), (113, true, 4), (114, true, 3), (116, true, 15), (117, true, 30), (119, true, 15), (121, true, 30), (123, true, 4), (125, true, 19), (126, true, 4), (127, true, 22), (128, true, 30), (129, true, 2), (130, true, 2), (131, true, 3), (133, true, 30), (134, true, 4), (135, true, 3), (137, true, 30), (138, true, 30), (140, true, 60), (141, true, 4), (142, true, 3), (145, true, 15), (146, true, 33), (147, true, 33), (148, true, 30), (149, true, 30), (150, true, 30), (151, true, 4), (152, true, 3), (153, false, 4), (154, true, 240), (155, true, 33), (156, true, 33), (157, true, 3), (159, false, 3), (160, true, 34), (161, false, 30), (162, true, 46), (163, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse46_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t2_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse46)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 12), (3, true, 12), (5, true, 10), (6, true, 10), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 2), (15, true, 2), (16, true, 32), (18, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (30, true, 2), (32, true, 2), (35, true, 2), (38, true, 2), (41, true, 2), (44, true, 2), (46, true, 10), (48, true, 10), (50, true, 10), (52, true, 2), (55, true, 2), (58, true, 2), (62, true, 2), (64, true, 2), (66, true, 2), (71, true, 60), (72, true, 2), (74, true, 2), (76, true, 2), (77, true, 12), (78, true, 10), (79, true, 10), (81, true, 10), (84, true, 10), (85, true, 2), (87, true, 2), (90, true, 2), (93, true, 2), (94, true, 12), (96, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (102, true, 50), (105, true, 2), (108, true, 2), (111, true, 2), (115, true, 2), (117, true, 10), (118, true, 10), (120, true, 10), (122, true, 10), (124, true, 10), (126, true, 20), (132, true, 2), (136, true, 2), (139, true, 10), (143, true, 2), (144, true, 5), (146, true, 12), (147, true, 12), (148, true, 10), (149, true, 10), (152, true, 2), (154, true, 10), (156, true, 14), (157, true, 12), (159, false, 12), (162, true, 60), (163, true, 20), (164, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse46_subset r hr


end ProofLab.Erdos1011N41
