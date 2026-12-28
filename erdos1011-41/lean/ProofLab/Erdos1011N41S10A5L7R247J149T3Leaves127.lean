import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse127

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf254 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse127)
    (cert := [(0, true, 340), (1, true, 340), (3, true, 100), (4, true, 310), (5, true, 340), (6, true, 310), (7, true, 1860), (10, true, 30), (12, true, 62), (14, true, 30), (17, true, 30), (19, true, 30), (21, true, 30), (23, true, 155), (24, true, 62), (25, true, 30), (26, true, 30), (27, true, 10), (28, true, 20), (29, true, 155), (31, true, 30), (33, true, 155), (34, true, 62), (35, true, 62), (37, true, 62), (38, true, 62), (40, true, 372), (41, true, 30), (42, true, 30), (43, true, 30), (44, true, 30), (45, true, 20), (46, true, 10), (48, true, 30), (50, true, 30), (51, true, 30), (52, true, 310), (53, true, 310), (54, true, 1860), (55, true, 1735), (56, true, 1860), (57, true, 310), (58, true, 1550), (63, true, 125), (64, true, 30), (67, true, 62), (68, true, 30), (70, true, 30), (73, true, 30), (74, true, 155), (75, true, 30), (77, true, 340), (78, true, 180), (79, true, 185), (80, true, 155), (83, true, 62), (84, true, 62), (87, true, 62), (88, true, 62), (90, true, 62), (91, true, 186), (92, true, 124), (93, true, 30), (96, true, 30), (97, true, 30), (98, true, 30), (101, true, 30), (102, true, 30), (104, true, 30), (106, true, 30), (109, true, 155), (110, true, 62), (111, true, 62), (113, true, 30), (114, true, 35), (115, true, 340), (116, true, 60), (118, true, 62), (119, true, 62), (121, true, 372), (122, true, 155), (123, true, 30), (125, true, 30), (128, true, 30), (129, true, 310), (130, true, 155), (131, true, 30), (133, true, 155), (134, true, 185), (136, true, 280), (138, true, 62), (139, true, 62), (140, true, 248), (141, true, 124), (142, true, 62), (143, true, 124), (144, true, 248), (146, true, 62), (148, true, 372), (149, true, 372), (151, true, 30), (153, true, 30), (155, true, 30), (157, true, 30), (159, true, 30), (161, true, 62), (162, true, 93), (163, true, 340), (164, true, 340), (165, true, 240), (166, true, 1828), (167, true, 310), (168, true, 30), (170, true, 705), (171, true, 6075), (173, false, 1550), (174, true, 310)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse127_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf255 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse127)
    (cert := [(0, true, 182), (1, true, 211), (2, true, 29), (4, true, 154), (5, true, 211), (6, true, 183), (7, true, 183), (8, true, 29), (9, true, 6), (10, true, 22), (11, true, 29), (13, true, 29), (14, true, 28), (15, true, 29), (16, true, 16), (17, true, 12), (18, true, 33), (20, true, 24), (21, true, 28), (22, true, 29), (23, true, 77), (25, true, 57), (26, true, 28), (27, true, 46), (28, true, 11), (29, true, 77), (30, true, 57), (32, true, 44), (33, true, 33), (36, true, 29), (39, true, 154), (41, true, 28), (42, true, 57), (43, true, 28), (44, true, 28), (46, true, 57), (47, true, 28), (49, true, 57), (51, true, 28), (52, true, 183), (53, true, 183), (54, true, 183), (55, true, 178), (59, true, 183), (60, true, 183), (61, true, 1579), (62, true, 29), (64, true, 77), (65, true, 29), (66, true, 29), (69, true, 28), (71, true, 28), (72, true, 57), (74, true, 77), (76, true, 28), (77, true, 182), (78, true, 211), (79, true, 105), (80, true, 77), (81, true, 29), (82, true, 29), (85, true, 29), (86, true, 29), (89, true, 141), (90, true, 42), (94, true, 28), (95, true, 57), (97, true, 28), (99, true, 28), (100, true, 57), (103, true, 28), (105, true, 57), (107, true, 28), (108, true, 29), (109, true, 77), (110, true, 29), (112, true, 29), (113, true, 28), (115, true, 182), (116, true, 21), (117, true, 29), (120, true, 183), (122, true, 77), (124, true, 57), (126, true, 28), (127, true, 57), (129, true, 125), (130, true, 106), (132, true, 57), (133, true, 77), (134, true, 61), (135, true, 9), (136, true, 161), (137, true, 29), (140, true, 183), (145, true, 183), (147, true, 183), (150, true, 154), (152, true, 28), (154, true, 57), (155, true, 14), (156, true, 14), (158, true, 28), (160, true, 28), (162, true, 77), (163, true, 182), (164, true, 182), (165, true, 211), (166, true, 211), (167, true, 154), (168, true, 28), (169, true, 29), (170, true, 498), (171, true, 727), (173, true, 366), (174, false, 1579)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse127_subset r hr


end ProofLab.Erdos1011N41
