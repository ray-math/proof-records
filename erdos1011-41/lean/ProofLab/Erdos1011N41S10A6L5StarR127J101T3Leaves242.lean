import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse242

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf484 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse242)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (45, true, 1), (46, true, 1), (47, true, 1), (57, true, 2), (64, true, 2), (65, true, 2), (66, true, 12), (79, true, 1), (80, true, 2), (81, true, 1), (83, true, 1), (85, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (96, true, 2), (101, true, 2), (102, true, 1), (103, true, 2), (104, true, 12), (105, true, 1), (106, true, 1), (108, true, 10), (117, true, 2), (123, true, 1), (125, true, 1), (126, true, 1), (127, true, 1), (128, true, 1), (129, true, 1), (133, true, 1), (134, true, 2), (137, true, 2), (141, true, 2), (146, true, 2), (149, true, 2), (153, true, 1), (154, true, 2), (156, true, 2), (157, true, 2), (158, true, 2), (163, true, 2), (164, true, 16), (167, true, 2), (168, true, 6), (169, true, 2), (170, true, 14), (171, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse242_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf485 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse242)
    (cert := [(0, true, 540), (3, true, 82), (5, true, 78), (6, true, 110), (7, true, 2), (8, true, 30), (10, true, 110), (11, true, 106), (12, true, 80), (13, true, 432), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 85), (46, true, 85), (47, true, 46), (48, true, 39), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 108), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 542), (65, true, 540), (66, true, 542), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 434), (79, true, 85), (80, true, 540), (81, true, 85), (82, true, 62), (83, true, 23), (84, true, 2), (85, true, 542), (86, true, 2), (87, true, 540), (88, true, 540), (89, true, 542), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 108), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 542), (102, true, 85), (103, true, 540), (104, true, 542), (105, true, 85), (106, true, 85), (107, true, 2), (109, true, 542), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (118, true, 108), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 2), (123, true, 23), (124, true, 108), (125, true, 23), (126, true, 39), (127, true, 23), (129, true, 23), (130, true, 147), (131, true, 23), (132, true, 39), (134, true, 108), (135, true, 85), (136, true, 64), (138, true, 108), (139, true, 2), (140, true, 2), (141, true, 108), (142, true, 2), (143, true, 2), (144, true, 2), (145, true, 2), (147, true, 108), (148, true, 2), (150, true, 108), (151, true, 2), (152, true, 31), (153, true, 23), (154, true, 460), (155, true, 540), (156, true, 540), (157, true, 542), (158, true, 540), (159, true, 30), (160, true, 2), (163, true, 542), (164, true, 1624), (166, true, 434), (167, true, 540), (168, true, 1622), (169, true, 542), (170, true, 1082), (171, true, 542)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse242_subset r hr


end ProofLab.Erdos1011N41
