import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse0)
    (cert := [(0, true, 566), (1, true, 254), (2, true, 566), (3, true, 286), (4, true, 254), (5, true, 286), (6, true, 540), (7, true, 312), (8, true, 280), (9, true, 270), (10, true, 566), (11, true, 322), (12, true, 566), (13, true, 566), (15, true, 566), (16, true, 566), (17, true, 410), (18, true, 566), (19, true, 566), (20, true, 26), (22, true, 26), (24, true, 26), (25, true, 26), (27, true, 26), (29, true, 26), (30, true, 810), (32, true, 26), (33, true, 26), (35, true, 26), (36, true, 26), (37, true, 810), (39, true, 6), (40, true, 20), (41, true, 222), (42, true, 222), (44, true, 26), (46, true, 222), (47, true, 810), (48, true, 26), (50, true, 810), (52, true, 26), (53, true, 810), (54, true, 810), (55, true, 1620), (57, true, 26), (58, true, 26), (60, true, 26), (62, true, 26), (63, true, 540), (64, true, 270), (66, true, 26), (67, true, 222), (69, true, 222), (70, true, 26), (71, true, 222), (72, true, 810), (74, true, 26), (75, true, 810), (77, true, 26), (78, true, 810), (79, true, 810), (80, true, 1620), (82, true, 26), (83, true, 222), (84, true, 222), (85, true, 26), (86, true, 222), (87, true, 810), (90, true, 26), (91, true, 810), (94, true, 26), (95, true, 810), (97, true, 540), (98, true, 270), (99, true, 1620), (104, true, 26), (105, true, 318), (106, true, 318), (107, true, 318), (108, true, 78), (109, true, 810), (110, true, 96), (111, true, 540), (112, true, 318), (113, true, 78), (115, true, 26), (117, true, 566), (118, true, 122), (119, true, 344), (121, true, 810), (122, true, 810), (124, true, 1620), (126, true, 26), (128, true, 810), (129, true, 810), (131, true, 1620), (132, true, 26), (134, true, 244), (135, true, 566), (137, true, 1620), (138, true, 1620), (139, true, 2430), (140, true, 248), (141, true, 222), (142, true, 222), (145, true, 183), (146, true, 540), (147, true, 286), (148, true, 254), (149, true, 540), (150, true, 540), (151, true, 26), (153, false, 7560), (154, false, 8592), (155, false, 10800)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 ++ [⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse0)
    (cert := [(0, true, 42), (1, true, 14), (2, true, 42), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 28), (7, true, 28), (8, true, 28), (9, true, 14), (10, true, 42), (11, true, 42), (12, true, 42), (13, true, 42), (14, true, 36), (15, true, 42), (16, true, 42), (19, true, 42), (20, true, 14), (21, true, 14), (23, true, 14), (25, true, 14), (26, true, 14), (28, true, 14), (30, true, 6), (31, true, 14), (33, true, 14), (34, true, 14), (36, true, 14), (38, true, 6), (39, true, 14), (41, true, 21), (42, true, 7), (43, true, 14), (45, true, 14), (46, true, 21), (47, true, 6), (49, true, 14), (50, true, 6), (51, true, 14), (53, true, 6), (54, true, 6), (55, true, 48), (56, true, 14), (58, true, 14), (59, true, 14), (61, true, 14), (63, true, 6), (65, true, 14), (68, true, 21), (69, true, 21), (70, true, 14), (71, true, 21), (72, true, 6), (73, true, 14), (75, true, 6), (76, true, 14), (78, true, 6), (79, true, 6), (80, true, 48), (81, true, 14), (83, true, 21), (84, true, 21), (85, true, 14), (86, true, 21), (88, true, 6), (89, true, 14), (92, true, 6), (93, true, 14), (96, true, 6), (98, true, 6), (100, true, 10), (101, true, 16), (102, true, 22), (103, true, 14), (105, true, 28), (106, true, 7), (107, true, 7), (108, true, 21), (109, true, 6), (111, true, 14), (112, true, 7), (113, true, 21), (114, true, 21), (116, true, 14), (117, true, 42), (119, true, 21), (120, true, 6), (122, true, 6), (123, true, 48), (125, true, 14), (127, true, 6), (129, true, 6), (130, true, 48), (133, true, 14), (135, true, 6), (136, true, 48), (138, true, 48), (139, true, 90), (140, true, 14), (143, true, 6), (144, true, 15), (146, true, 28), (147, true, 14), (148, true, 14), (149, true, 28), (150, true, 28), (151, true, 14), (152, false, 280), (153, false, 350), (154, false, 182), (155, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R127J101t3_sparse0_subset r hr


end ProofLab.Erdos1011N41
