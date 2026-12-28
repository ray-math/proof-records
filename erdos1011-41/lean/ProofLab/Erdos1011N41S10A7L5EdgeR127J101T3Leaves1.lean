import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse1)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (6, true, 2), (9, true, 1), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (35, true, 2), (47, true, 2), (50, true, 1), (52, true, 1), (54, true, 1), (56, true, 2), (59, true, 2), (61, true, 2), (62, true, 2), (63, true, 4), (74, true, 2), (77, true, 1), (80, true, 1), (82, true, 1), (84, true, 2), (87, true, 2), (89, true, 2), (90, true, 2), (91, true, 4), (93, true, 1), (95, true, 1), (97, true, 1), (100, true, 2), (104, true, 2), (106, true, 2), (107, true, 2), (110, true, 4), (113, true, 1), (114, true, 1), (115, true, 1), (117, true, 2), (119, true, 2), (120, true, 1), (123, true, 2), (125, true, 1), (126, true, 2), (127, true, 2), (128, true, 4), (130, true, 2), (131, true, 2), (133, true, 4), (135, true, 2), (136, true, 4), (137, true, 4), (140, true, 6), (141, true, 1), (142, true, 1), (143, true, 1), (145, true, 2), (148, true, 2), (154, false, 34), (155, true, 2), (156, false, 31)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse1)
    (cert := [(0, true, 362), (2, true, 162), (4, true, 486), (6, true, 162), (7, true, 162), (8, true, 162), (9, true, 448), (10, true, 324), (11, true, 324), (12, true, 114), (13, true, 486), (14, true, 362), (15, true, 476), (16, true, 476), (17, true, 362), (18, true, 476), (19, true, 476), (21, true, 348), (22, true, 486), (23, true, 162), (24, true, 162), (25, true, 162), (26, true, 124), (27, true, 38), (28, true, 124), (29, true, 124), (30, true, 162), (31, true, 124), (32, true, 124), (33, true, 162), (34, true, 124), (35, true, 124), (36, true, 162), (37, true, 10), (38, true, 152), (39, true, 10), (40, true, 10), (41, true, 162), (42, true, 10), (43, true, 10), (44, true, 162), (45, true, 10), (46, true, 10), (48, true, 162), (49, true, 114), (50, true, 219), (51, true, 124), (52, true, 219), (53, true, 152), (54, true, 219), (55, true, 124), (56, true, 124), (57, true, 162), (58, true, 124), (59, true, 124), (60, true, 162), (61, true, 124), (63, true, 562), (64, true, 162), (65, true, 10), (66, true, 152), (67, true, 10), (68, true, 10), (69, true, 162), (70, true, 10), (71, true, 10), (72, true, 162), (73, true, 10), (74, true, 10), (75, true, 162), (76, true, 114), (77, true, 195), (78, true, 24), (79, true, 124), (80, true, 219), (81, true, 152), (82, true, 219), (83, true, 124), (84, true, 124), (85, true, 162), (86, true, 124), (87, true, 124), (88, true, 162), (89, true, 124), (91, true, 562), (92, true, 162), (93, true, 219), (94, true, 10), (95, true, 219), (96, true, 152), (97, true, 219), (98, true, 10), (99, true, 10), (101, true, 162), (102, true, 10), (103, true, 10), (105, true, 162), (106, true, 10), (108, true, 224), (109, true, 224), (111, true, 162), (112, true, 114), (113, true, 253), (114, true, 115), (115, true, 115), (116, true, 174), (117, true, 124), (118, true, 10), (119, true, 334), (120, true, 115), (121, true, 198), (122, true, 152), (123, true, 362), (124, true, 38), (125, true, 257), (126, true, 124), (128, true, 562), (129, true, 162), (130, true, 124), (132, true, 562), (134, true, 162), (136, true, 562), (138, true, 438), (139, true, 1000), (141, true, 162), (144, true, 219), (145, true, 324), (146, true, 162), (147, true, 286), (148, true, 448), (149, true, 324), (150, true, 38), (151, true, 10), (152, true, 114), (153, false, 3076), (154, false, 7994), (155, true, 324), (156, true, 438)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse1_subset r hr


end ProofLab.Erdos1011N41
