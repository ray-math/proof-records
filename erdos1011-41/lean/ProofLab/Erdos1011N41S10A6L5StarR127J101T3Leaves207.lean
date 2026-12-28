import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse207

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf414 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse207)
    (cert := [(0, true, 844), (1, true, 92), (2, true, 36), (4, true, 156), (5, true, 156), (6, true, 156), (8, true, 156), (11, true, 156), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 4), (23, true, 4), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 8), (37, true, 78), (38, true, 78), (39, true, 8), (41, true, 78), (42, true, 8), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 148), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 836), (56, true, 836), (57, true, 680), (58, true, 8), (59, true, 8), (60, true, 156), (61, true, 156), (63, true, 8), (64, true, 8), (65, true, 156), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 78), (70, true, 156), (71, true, 117), (72, true, 8), (74, true, 78), (75, true, 164), (76, true, 86), (77, true, 94), (78, true, 164), (79, true, 32), (80, true, 281), (81, true, 156), (83, true, 8), (84, true, 8), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (89, true, 132), (90, true, 24), (91, true, 8), (92, true, 8), (93, true, 8), (95, true, 78), (97, true, 78), (98, true, 8), (99, true, 54), (100, true, 24), (101, true, 8), (102, true, 8), (103, true, 8), (104, true, 8), (105, true, 8), (106, true, 8), (107, true, 156), (108, true, 8), (109, true, 8), (110, true, 8), (111, true, 164), (112, true, 70), (115, true, 195), (116, true, 39), (117, true, 8), (119, true, 164), (120, true, 8), (122, true, 62), (125, true, 156), (126, true, 8), (127, true, 8), (128, true, 8), (129, true, 156), (130, true, 8), (131, true, 8), (132, true, 8), (133, true, 156), (134, true, 156), (135, true, 8), (137, true, 78), (138, true, 752), (139, true, 128), (140, true, 844), (141, true, 164), (142, true, 164), (143, true, 156), (144, true, 8), (145, true, 1672), (146, false, 8), (147, true, 156), (148, false, 680), (149, true, 821), (150, false, 195), (151, true, 156), (152, true, 156), (153, false, 8), (154, true, 156), (155, true, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse207_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf415 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse207)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (50, true, 2), (55, true, 8), (57, true, 6), (61, true, 2), (62, true, 12), (69, true, 2), (71, true, 10), (73, true, 2), (80, true, 8), (81, true, 2), (82, true, 8), (90, true, 2), (94, true, 2), (96, true, 2), (99, true, 2), (107, true, 2), (113, true, 2), (114, true, 2), (115, true, 4), (118, true, 2), (121, true, 2), (122, true, 2), (123, true, 2), (124, true, 2), (129, true, 2), (133, true, 2), (134, true, 2), (136, true, 1), (138, true, 6), (140, true, 8), (141, true, 2), (142, true, 2), (143, true, 2), (145, true, 8), (147, true, 10), (148, false, 6), (149, true, 8), (150, false, 12), (152, true, 2), (153, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse207_subset r hr


end ProofLab.Erdos1011N41
