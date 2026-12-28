import ProofLab.Erdos1011N41S10A5L7R511J405T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t2_sparse1)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 1), (50, true, 1), (55, true, 2), (57, true, 3), (62, true, 2), (65, true, 1), (67, true, 1), (68, true, 2), (69, true, 2), (72, true, 2), (74, true, 2), (85, true, 2), (108, true, 2), (126, true, 2), (129, true, 2), (131, true, 2), (143, true, 1), (144, true, 1), (149, true, 2), (150, true, 2), (152, true, 2), (158, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(526, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(525, (1 : Int))], some (1 : Int), none⟩, ⟨[(17, (1 : Int))], some (1 : Int), none⟩, ⟨[(25, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t2_sparse1)
    (cert := [(0, true, 52), (6, true, 52), (7, true, 44), (9, true, 140), (12, true, 122), (13, true, 44), (14, true, 138), (15, true, 10), (16, true, 18), (17, true, 4), (18, true, 4), (19, true, 10), (20, true, 16), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (25, true, 26), (26, true, 18), (27, true, 8), (28, true, 26), (29, true, 26), (30, true, 6), (31, true, 10), (32, true, 8), (33, true, 8), (34, true, 6), (35, true, 2), (36, true, 8), (37, true, 26), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 104), (42, true, 16), (43, true, 18), (45, true, 26), (46, true, 18), (47, true, 66), (48, true, 18), (51, true, 18), (52, true, 16), (53, true, 16), (54, true, 16), (55, true, 18), (56, true, 8), (58, true, 16), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 18), (63, true, 6), (64, true, 2), (66, true, 18), (68, true, 18), (69, true, 26), (70, true, 8), (71, true, 26), (72, true, 8), (73, true, 16), (75, true, 18), (76, true, 10), (77, true, 2), (78, true, 8), (79, true, 26), (80, true, 362), (81, true, 16), (82, true, 16), (83, true, 16), (84, true, 16), (86, true, 34), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 8), (95, true, 26), (96, true, 26), (97, true, 26), (98, true, 26), (99, true, 26), (100, true, 26), (101, true, 26), (102, true, 26), (103, true, 430), (104, true, 16), (105, true, 16), (106, true, 16), (107, true, 16), (109, true, 34), (110, true, 8), (111, true, 8), (112, true, 8), (113, true, 8), (114, true, 8), (115, true, 8), (116, true, 8), (117, true, 8), (118, true, 26), (119, true, 26), (120, true, 26), (121, true, 26), (122, true, 26), (123, true, 26), (124, true, 26), (125, true, 26), (127, true, 18), (128, true, 16), (129, true, 34), (130, true, 16), (132, true, 34), (133, true, 8), (134, true, 8), (135, true, 8), (136, true, 8), (137, true, 8), (138, true, 26), (139, true, 26), (140, true, 26), (141, true, 26), (142, true, 26), (143, true, 9), (144, true, 36), (145, true, 52), (146, true, 52), (147, true, 52), (148, true, 156), (149, true, 18), (150, true, 140), (151, true, 52), (152, true, 18), (153, true, 10), (154, true, 8), (155, true, 16), (156, true, 16), (157, true, 6), (158, true, 6), (159, false, 8), (160, false, 26), (161, false, 8), (162, false, 26), (163, false, 8), (164, false, 26), (165, false, 362), (166, false, 66), (167, false, 430), (168, false, 8), (169, false, 294), (170, false, 204), (171, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R511J405t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
