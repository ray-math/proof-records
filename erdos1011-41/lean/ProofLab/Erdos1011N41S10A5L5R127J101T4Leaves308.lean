import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse308

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf616 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse308)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (7, true, 42), (8, true, 42), (9, true, 42), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 36), (17, true, 8), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (26, true, 6), (27, true, 38), (28, true, 21), (29, true, 2), (30, true, 21), (31, true, 21), (33, true, 2), (34, true, 2), (36, true, 10), (37, true, 34), (38, true, 2), (39, true, 2), (40, true, 42), (42, true, 2), (44, true, 2), (47, true, 6), (48, true, 38), (49, true, 18), (51, true, 26), (52, true, 8), (53, true, 418), (55, true, 42), (56, true, 42), (57, true, 42), (58, true, 2), (60, true, 42), (62, true, 146), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 44), (69, true, 21), (70, true, 2), (71, true, 21), (74, true, 21), (75, true, 42), (76, true, 42), (77, true, 2), (78, true, 2), (79, true, 44), (80, true, 2), (81, true, 2), (83, true, 44), (84, true, 2), (86, true, 44), (87, true, 44), (89, true, 21), (90, true, 2), (93, true, 21), (94, true, 21), (96, true, 2), (97, true, 2), (99, true, 44), (100, true, 2), (101, true, 2), (103, true, 44), (104, true, 2), (106, true, 44), (107, true, 44), (108, true, 2), (109, true, 21), (110, true, 42), (112, true, 2), (114, true, 44), (115, true, 21), (116, true, 21), (117, true, 21), (123, true, 21), (124, true, 21), (126, true, 21), (129, true, 2), (130, true, 44), (131, true, 44), (132, true, 2), (134, true, 44), (135, true, 44), (138, true, 44), (140, true, 2), (141, true, 19), (144, true, 42), (145, true, 42), (146, true, 40), (147, true, 42), (149, false, 8), (150, false, 418), (152, true, 42), (153, false, 146), (154, true, 126), (155, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse308_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf617 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse308)
    (cert := [(0, true, 7), (4, true, 7), (5, true, 7), (6, true, 7), (7, true, 7), (9, true, 7), (10, true, 1), (18, true, 2), (19, true, 6), (24, true, 1), (25, true, 7), (28, true, 8), (30, true, 8), (31, true, 7), (32, true, 1), (35, true, 5), (36, true, 3), (41, true, 1), (43, true, 7), (45, true, 7), (46, true, 1), (49, true, 3), (50, true, 5), (52, true, 65), (53, true, 33), (54, true, 27), (59, true, 7), (61, true, 7), (63, true, 7), (67, true, 8), (69, true, 8), (72, true, 8), (73, true, 8), (79, true, 8), (82, true, 8), (85, true, 8), (87, true, 8), (88, true, 8), (91, true, 1), (92, true, 1), (93, true, 6), (95, true, 8), (98, true, 8), (102, true, 8), (105, true, 8), (107, true, 8), (109, true, 1), (110, true, 9), (111, true, 6), (113, true, 8), (115, true, 9), (117, true, 3), (118, true, 1), (119, true, 3), (120, true, 2), (121, true, 9), (122, true, 1), (125, true, 16), (127, true, 6), (128, true, 2), (130, true, 8), (131, true, 8), (133, true, 8), (135, true, 8), (136, true, 7), (137, true, 1), (139, true, 4), (142, true, 7), (143, true, 7), (144, true, 7), (146, true, 7), (149, false, 65), (150, false, 33), (152, true, 14), (153, true, 7), (154, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse308_subset r hr


end ProofLab.Erdos1011N41
