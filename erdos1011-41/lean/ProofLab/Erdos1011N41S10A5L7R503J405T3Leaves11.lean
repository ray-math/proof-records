import ProofLab.Erdos1011N41S10A5L7R503J405T3Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse11)
    (cert := [(0, true, 38), (1, true, 24), (3, true, 38), (4, true, 23), (5, true, 12), (6, true, 28), (7, true, 28), (8, true, 28), (9, true, 14), (10, true, 14), (11, true, 5), (13, true, 14), (14, true, 5), (15, true, 5), (17, true, 5), (18, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 2), (24, true, 3), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 5), (36, true, 28), (37, true, 5), (39, true, 5), (42, true, 5), (43, true, 5), (45, true, 1), (46, true, 4), (47, true, 5), (48, true, 5), (49, true, 5), (51, true, 14), (52, true, 28), (53, true, 24), (54, true, 18), (55, true, 14), (56, true, 5), (58, true, 5), (59, true, 5), (61, true, 5), (63, true, 7), (64, true, 16), (65, true, 19), (66, true, 5), (69, true, 28), (71, true, 14), (72, true, 5), (73, true, 19), (74, true, 4), (75, true, 19), (76, true, 33), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 230), (84, true, 28), (86, true, 5), (88, true, 5), (90, true, 5), (92, true, 5), (93, true, 3), (95, true, 2), (97, true, 5), (100, true, 5), (102, true, 5), (103, true, 5), (104, true, 5), (105, true, 5), (106, true, 5), (107, true, 5), (108, true, 5), (109, true, 5), (110, true, 5), (111, true, 22), (112, true, 6), (113, true, 5), (115, true, 5), (116, true, 4), (117, true, 1), (119, true, 5), (120, true, 5), (122, true, 3), (123, true, 2), (124, true, 5), (126, true, 5), (128, true, 5), (129, true, 5), (130, true, 5), (131, true, 5), (132, true, 5), (133, true, 5), (134, true, 3), (135, true, 2), (136, true, 5), (138, true, 28), (139, true, 3), (141, true, 25), (142, true, 1), (143, true, 27), (145, true, 28), (146, true, 5), (148, true, 5), (150, true, 5), (153, true, 5), (155, true, 5), (156, true, 5), (157, true, 5), (158, true, 5), (159, true, 5), (160, true, 5), (161, true, 14), (162, true, 38), (163, true, 38), (164, true, 38), (165, true, 38), (166, true, 38), (167, true, 38), (168, true, 10), (169, true, 38), (170, true, 28), (171, true, 5), (172, true, 5), (173, true, 5), (174, true, 5), (175, false, 230), (176, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse11)
    (cert := [(0, true, 16), (1, true, 41), (2, true, 50), (3, true, 66), (4, true, 50), (5, true, 25), (6, true, 50), (7, true, 50), (8, true, 50), (9, true, 25), (10, true, 25), (12, true, 16), (13, true, 25), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 14), (20, true, 2), (26, true, 16), (27, true, 16), (28, true, 16), (29, true, 14), (30, true, 2), (35, true, 50), (37, true, 4), (38, true, 12), (40, true, 16), (41, true, 16), (44, true, 16), (50, true, 324), (51, true, 25), (53, true, 41), (54, true, 34), (55, true, 25), (57, true, 16), (60, true, 16), (62, true, 16), (64, true, 32), (65, true, 43), (67, true, 2), (68, true, 14), (70, true, 50), (71, true, 25), (73, true, 41), (75, true, 34), (76, true, 66), (77, true, 7), (82, true, 118), (83, true, 50), (85, true, 68), (87, true, 16), (89, true, 16), (91, true, 16), (94, true, 16), (96, true, 16), (98, true, 2), (99, true, 14), (101, true, 16), (111, true, 50), (113, true, 16), (114, true, 16), (116, true, 16), (118, true, 10), (119, true, 6), (121, true, 16), (122, true, 16), (125, true, 16), (126, true, 4), (127, true, 12), (137, true, 50), (140, true, 50), (142, true, 50), (144, true, 50), (147, true, 16), (148, true, 16), (149, true, 16), (151, true, 8), (152, true, 8), (154, true, 16), (161, true, 25), (162, true, 66), (163, true, 66), (164, true, 66), (165, true, 66), (166, true, 66), (167, true, 66), (168, true, 66), (169, true, 66), (170, true, 50), (172, true, 16), (173, true, 23), (175, true, 118), (176, false, 84), (177, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse11_subset r hr


end ProofLab.Erdos1011N41
