import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse89

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf178 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse89)
    (cert := [(4, true, 38), (6, true, 38), (8, true, 38), (9, true, 38), (10, true, 38), (11, true, 38), (12, true, 38), (14, true, 6), (15, true, 6), (17, true, 6), (19, true, 6), (20, true, 6), (22, true, 30), (23, true, 14), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 44), (31, true, 19), (33, true, 6), (34, true, 19), (37, true, 19), (38, true, 4), (39, true, 2), (41, true, 6), (43, true, 30), (45, true, 14), (46, true, 6), (47, true, 6), (48, true, 44), (49, true, 6), (50, true, 44), (51, true, 44), (53, true, 38), (55, true, 6), (57, true, 6), (59, true, 6), (61, true, 6), (63, true, 44), (64, true, 19), (65, true, 4), (67, true, 2), (68, true, 19), (70, true, 38), (71, true, 19), (73, true, 6), (75, true, 6), (77, true, 44), (79, true, 6), (80, true, 6), (82, true, 12), (83, true, 32), (84, true, 6), (87, true, 44), (89, true, 44), (91, true, 19), (92, true, 6), (94, true, 19), (96, true, 19), (98, true, 6), (100, true, 6), (102, true, 44), (103, true, 6), (104, true, 6), (105, true, 44), (106, true, 6), (108, true, 44), (110, true, 44), (111, true, 6), (113, true, 38), (115, true, 19), (116, true, 6), (118, true, 12), (120, true, 32), (121, true, 19), (122, true, 19), (123, true, 19), (126, true, 38), (127, true, 19), (128, true, 6), (131, true, 44), (134, true, 44), (135, true, 6), (136, true, 44), (137, true, 44), (138, true, 44), (139, true, 6), (140, true, 13), (141, true, 38), (142, true, 38), (143, true, 38), (144, true, 38), (145, true, 32), (146, true, 38), (147, false, 450), (149, true, 38), (150, true, 38), (151, true, 38), (152, false, 412), (154, true, 38), (155, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse89_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf179 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse89)
    (cert := [(0, true, 6), (1, true, 1), (2, true, 1), (3, true, 6), (5, true, 5), (6, true, 5), (7, true, 5), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (20, true, 1), (21, true, 1), (23, true, 6), (24, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 7), (30, true, 3), (32, true, 1), (35, true, 3), (36, true, 3), (38, true, 1), (40, true, 1), (42, true, 1), (43, true, 5), (44, true, 1), (46, true, 1), (47, true, 1), (48, true, 7), (49, true, 1), (50, true, 7), (51, true, 7), (52, true, 63), (54, true, 1), (56, true, 1), (58, true, 1), (60, true, 1), (62, true, 7), (64, true, 3), (66, true, 1), (68, true, 1), (69, true, 2), (71, true, 3), (72, true, 1), (74, true, 1), (76, true, 7), (78, true, 1), (80, true, 1), (81, true, 7), (85, true, 1), (86, true, 7), (88, true, 3), (90, true, 4), (91, true, 3), (93, true, 1), (94, true, 3), (95, true, 3), (97, true, 1), (99, true, 1), (101, true, 7), (103, true, 1), (104, true, 1), (105, true, 7), (107, true, 1), (109, true, 7), (110, true, 7), (112, true, 1), (113, true, 3), (114, true, 6), (117, true, 1), (119, true, 7), (121, true, 6), (124, true, 3), (125, true, 6), (127, true, 3), (129, true, 1), (130, true, 7), (132, true, 1), (133, true, 6), (135, true, 1), (136, true, 7), (137, true, 7), (138, true, 7), (139, true, 1), (140, true, 2), (141, true, 5), (142, true, 6), (144, true, 6), (145, true, 6), (146, true, 6), (147, false, 80), (149, true, 6), (150, true, 6), (151, true, 6), (152, true, 6), (153, false, 63)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse89_subset r hr


end ProofLab.Erdos1011N41
