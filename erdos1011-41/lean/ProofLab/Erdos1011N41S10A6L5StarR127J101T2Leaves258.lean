import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse258

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf516 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse258)
    (cert := [(86, true, 1), (89, true, 1), (90, true, 1), (119, true, 1), (168, true, 1), (175, false, 1), (176, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse258_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf517 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], none, some (0 : Int)⟩, ⟨[(948, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(773, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse258)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 6), (3, true, 2), (4, true, 20), (5, true, 14), (6, true, 3), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 20), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 20), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 10), (41, true, 10), (42, true, 1), (43, true, 10), (44, true, 1), (45, true, 20), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 20), (51, true, 1), (52, true, 20), (53, true, 1), (54, true, 20), (55, true, 40), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 380), (66, true, 1), (67, true, 200), (68, true, 1), (69, true, 20), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 10), (75, true, 10), (76, true, 1), (77, true, 2), (78, true, 8), (79, true, 180), (80, true, 1), (81, true, 20), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (87, true, 21), (88, true, 193), (91, true, 20), (92, true, 1), (93, true, 1), (94, true, 20), (95, true, 40), (96, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 10), (101, true, 10), (102, true, 1), (103, true, 10), (104, true, 1), (105, true, 20), (106, true, 1), (107, true, 1), (108, true, 1), (109, true, 1), (110, true, 20), (111, true, 1), (112, true, 16), (113, true, 11), (114, true, 21), (115, true, 20), (116, true, 20), (117, true, 20), (118, true, 21), (119, true, 401), (120, true, 21), (121, true, 1), (122, true, 20), (123, true, 40), (124, true, 1), (125, true, 1), (126, true, 1), (127, true, 1), (128, true, 10), (129, true, 10), (130, true, 10), (131, true, 20), (132, true, 20), (133, true, 10), (134, true, 1), (135, true, 19), (136, true, 11), (137, true, 20), (138, true, 1), (139, true, 20), (140, true, 40), (141, true, 1), (142, true, 1), (143, true, 1), (144, true, 1), (145, true, 20), (146, true, 20), (147, true, 40), (148, true, 1), (149, true, 20), (150, true, 40), (151, true, 1), (152, true, 40), (153, true, 1), (154, true, 10), (155, true, 21), (156, true, 20), (157, true, 21), (158, true, 400), (159, true, 20), (160, true, 20), (161, true, 1), (164, false, 380), (166, true, 200), (167, false, 20), (168, true, 483), (169, true, 48), (170, false, 1), (172, false, 180), (175, true, 214)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse258_subset r hr


end ProofLab.Erdos1011N41
