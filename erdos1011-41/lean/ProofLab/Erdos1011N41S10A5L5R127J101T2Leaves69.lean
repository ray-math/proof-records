import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse69

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf138 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse69)
    (cert := [(0, true, 40), (1, true, 42), (2, true, 42), (6, true, 42), (7, true, 42), (10, true, 42), (11, true, 42), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 30), (19, true, 14), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 6), (26, true, 38), (27, true, 42), (28, true, 2), (29, true, 42), (31, true, 42), (33, true, 2), (34, true, 2), (35, true, 26), (36, true, 18), (38, true, 2), (39, true, 2), (40, true, 40), (41, true, 4), (43, true, 2), (44, true, 6), (45, true, 38), (47, true, 42), (48, true, 2), (50, true, 148), (51, true, 320), (52, true, 42), (53, true, 210), (54, true, 42), (55, true, 2), (56, true, 42), (57, true, 104), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 44), (62, true, 42), (63, true, 42), (65, true, 2), (67, true, 42), (69, true, 42), (70, true, 42), (71, true, 2), (72, true, 2), (74, true, 44), (75, true, 2), (76, true, 2), (77, true, 44), (79, true, 2), (80, true, 44), (82, true, 44), (84, true, 42), (85, true, 2), (87, true, 42), (90, true, 168), (92, true, 2), (93, true, 2), (94, true, 44), (96, true, 2), (97, true, 2), (98, true, 44), (100, true, 2), (102, true, 44), (103, true, 44), (105, true, 2), (107, true, 84), (108, true, 2), (109, true, 44), (110, true, 42), (112, true, 42), (113, true, 42), (115, true, 84), (117, true, 42), (119, true, 2), (120, true, 44), (121, true, 44), (122, true, 2), (124, true, 44), (125, true, 44), (127, true, 44), (128, true, 2), (129, true, 19), (130, true, 42), (131, true, 42), (132, true, 42), (133, true, 42), (134, false, 148), (135, false, 320), (136, true, 42), (137, true, 42), (138, false, 104), (139, true, 252), (140, true, 42), (141, true, 42), (144, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse69_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf139 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse69)
    (cert := [(2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (20, true, 2), (26, true, 2), (27, true, 2), (30, true, 2), (32, true, 2), (37, true, 2), (42, true, 2), (46, true, 2), (49, true, 2), (50, true, 6), (51, true, 10), (52, true, 2), (53, true, 2), (54, true, 2), (57, true, 8), (61, true, 2), (62, true, 36), (64, true, 2), (66, true, 2), (68, true, 2), (70, true, 2), (73, true, 2), (78, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (86, true, 2), (88, true, 2), (89, true, 36), (91, true, 2), (95, true, 2), (99, true, 2), (101, true, 2), (103, true, 2), (104, true, 34), (106, true, 4), (109, true, 2), (111, true, 4), (114, true, 2), (116, true, 4), (118, true, 2), (120, true, 2), (121, true, 2), (123, true, 2), (126, true, 2), (127, true, 2), (129, true, 1), (130, true, 2), (131, true, 2), (132, true, 2), (133, true, 2), (134, false, 6), (135, false, 10), (136, true, 2), (138, false, 8), (139, true, 4), (140, true, 36), (141, true, 2), (142, true, 38), (145, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse69_subset r hr


end ProofLab.Erdos1011N41
