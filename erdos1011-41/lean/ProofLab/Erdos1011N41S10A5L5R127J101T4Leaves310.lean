import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse310

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf620 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse310)
    (cert := [(0, true, 12), (1, true, 2), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 12), (9, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 2), (22, true, 2), (23, true, 12), (28, true, 12), (29, true, 2), (31, true, 12), (32, true, 2), (34, true, 12), (35, true, 2), (37, true, 14), (41, true, 10), (43, true, 4), (46, true, 2), (48, true, 12), (51, true, 12), (53, true, 2), (56, true, 10), (57, true, 4), (58, true, 64), (59, true, 12), (60, true, 2), (62, true, 128), (66, true, 14), (67, true, 12), (68, true, 2), (70, true, 12), (71, true, 69), (73, true, 12), (74, true, 2), (75, true, 2), (76, true, 12), (79, true, 14), (83, true, 14), (85, true, 14), (86, true, 14), (88, true, 14), (92, true, 14), (93, true, 10), (94, true, 4), (97, true, 14), (101, true, 14), (103, true, 14), (104, true, 14), (105, true, 57), (112, true, 28), (114, true, 14), (117, true, 9), (118, true, 19), (119, true, 14), (120, true, 10), (123, true, 18), (124, true, 12), (125, true, 2), (127, true, 14), (129, true, 14), (131, true, 14), (132, true, 14), (133, true, 14), (134, true, 7), (137, true, 12), (138, true, 12), (141, true, 12), (142, true, 12), (144, false, 64), (145, true, 12), (146, false, 2), (147, false, 128), (148, false, 57), (149, true, 81)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse310_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf621 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse310)
    (cert := [(2, true, 6), (3, true, 6), (5, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 3), (19, true, 2), (20, true, 5), (21, true, 11), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 11), (30, true, 3), (33, true, 5), (34, true, 3), (36, true, 3), (38, true, 3), (39, true, 2), (40, true, 5), (42, true, 11), (44, true, 5), (45, true, 5), (47, true, 11), (49, true, 4), (50, true, 1), (52, true, 1), (53, true, 6), (54, true, 4), (55, true, 11), (58, true, 20), (59, true, 99), (60, true, 68), (61, true, 5), (62, true, 154), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 11), (67, true, 3), (69, true, 20), (72, true, 5), (74, true, 3), (76, true, 3), (77, true, 5), (78, true, 5), (80, true, 11), (81, true, 5), (82, true, 5), (83, true, 11), (84, true, 5), (85, true, 11), (86, true, 11), (87, true, 3), (89, true, 73), (90, true, 5), (91, true, 3), (93, true, 3), (95, true, 5), (96, true, 5), (98, true, 11), (99, true, 5), (100, true, 5), (101, true, 11), (102, true, 5), (103, true, 11), (104, true, 11), (106, true, 6), (107, true, 26), (108, true, 79), (109, true, 5), (110, true, 3), (111, true, 6), (113, true, 5), (114, true, 11), (115, true, 6), (116, true, 3), (120, true, 3), (121, true, 3), (122, true, 3), (126, true, 5), (128, true, 11), (129, true, 11), (130, true, 5), (131, true, 11), (132, true, 11), (133, true, 11), (135, true, 2), (136, true, 1), (139, true, 6), (140, true, 6), (141, true, 1), (142, true, 6), (144, false, 20), (145, true, 99), (146, false, 68), (147, false, 154), (148, true, 111), (149, false, 20), (150, false, 73)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse310_subset r hr


end ProofLab.Erdos1011N41
