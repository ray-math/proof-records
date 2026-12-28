import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse304

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf608 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse304)
    (cert := [(0, true, 38), (1, true, 42), (2, true, 42), (5, true, 42), (10, true, 42), (11, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 30), (18, true, 16), (19, true, 4), (21, true, 4), (23, true, 4), (25, true, 4), (27, true, 12), (28, true, 34), (29, true, 21), (31, true, 4), (32, true, 21), (33, true, 21), (34, true, 4), (36, true, 4), (39, true, 18), (40, true, 6), (41, true, 22), (42, true, 4), (43, true, 4), (45, true, 38), (47, true, 8), (48, true, 4), (51, true, 20), (52, true, 26), (53, true, 42), (54, true, 4), (55, true, 128), (56, true, 450), (57, true, 42), (58, true, 42), (59, true, 42), (60, true, 4), (61, true, 42), (62, true, 42), (63, true, 42), (64, true, 42), (66, true, 62), (67, true, 4), (69, true, 4), (71, true, 4), (72, true, 46), (73, true, 21), (74, true, 4), (76, true, 21), (77, true, 21), (80, true, 4), (81, true, 4), (82, true, 46), (83, true, 4), (84, true, 4), (85, true, 46), (86, true, 4), (87, true, 46), (89, true, 46), (91, true, 21), (92, true, 4), (95, true, 21), (96, true, 21), (99, true, 4), (100, true, 4), (101, true, 46), (102, true, 4), (103, true, 4), (104, true, 46), (106, true, 4), (107, true, 46), (108, true, 46), (110, true, 4), (111, true, 21), (112, true, 21), (113, true, 21), (115, true, 4), (117, true, 46), (118, true, 21), (119, true, 42), (121, true, 21), (122, true, 21), (123, true, 21), (124, true, 4), (125, true, 46), (126, true, 46), (127, true, 4), (129, true, 46), (130, true, 46), (131, true, 46), (132, true, 4), (133, true, 17), (134, true, 42), (136, true, 42), (137, true, 42), (138, true, 42), (139, true, 42), (141, false, 128), (142, false, 450), (143, true, 42), (144, true, 84), (145, false, 62), (147, true, 84), (150, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse304_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf609 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse304)
    (cert := [(1, true, 4), (3, true, 38), (4, true, 38), (6, true, 42), (7, true, 42), (8, true, 42), (9, true, 42), (10, true, 42), (11, true, 4), (12, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 16), (18, true, 30), (19, true, 4), (20, true, 4), (22, true, 4), (24, true, 4), (26, true, 12), (28, true, 34), (29, true, 21), (30, true, 4), (32, true, 21), (33, true, 21), (34, true, 4), (35, true, 4), (37, true, 6), (38, true, 38), (39, true, 2), (42, true, 4), (44, true, 4), (45, true, 18), (46, true, 28), (49, true, 4), (50, true, 46), (53, true, 4), (54, true, 42), (55, true, 162), (56, true, 362), (60, true, 4), (61, true, 42), (62, true, 42), (64, true, 42), (65, true, 84), (66, true, 158), (68, true, 4), (70, true, 4), (71, true, 4), (72, true, 46), (73, true, 21), (74, true, 4), (75, true, 21), (78, true, 21), (79, true, 42), (80, true, 4), (81, true, 4), (82, true, 46), (83, true, 4), (84, true, 4), (85, true, 46), (86, true, 4), (88, true, 46), (89, true, 46), (90, true, 21), (93, true, 4), (94, true, 21), (96, true, 21), (97, true, 42), (98, true, 42), (99, true, 4), (100, true, 4), (101, true, 46), (102, true, 4), (103, true, 4), (105, true, 46), (106, true, 4), (107, true, 46), (109, true, 46), (110, true, 4), (111, true, 21), (113, true, 21), (114, true, 21), (115, true, 4), (116, true, 46), (119, true, 21), (120, true, 42), (121, true, 42), (122, true, 21), (124, true, 4), (125, true, 46), (126, true, 46), (127, true, 4), (128, true, 46), (130, true, 46), (131, true, 46), (132, true, 4), (133, true, 17), (134, true, 42), (135, true, 42), (136, true, 42), (138, true, 42), (139, true, 42), (141, false, 162), (142, false, 362), (144, true, 84), (145, false, 158), (147, true, 126), (148, false, 42), (149, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse304_subset r hr


end ProofLab.Erdos1011N41
