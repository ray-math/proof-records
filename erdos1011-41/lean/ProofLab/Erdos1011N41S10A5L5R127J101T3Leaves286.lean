import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse286

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf572 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse286)
    (cert := [(0, true, 220), (3, true, 198), (6, true, 198), (8, true, 900), (9, true, 900), (10, true, 702), (12, true, 22), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 22), (17, true, 22), (18, true, 22), (19, true, 22), (20, true, 22), (21, true, 22), (22, true, 90), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 90), (36, true, 22), (37, true, 22), (38, true, 22), (39, true, 99), (41, true, 99), (43, true, 22), (44, true, 99), (46, true, 54), (47, true, 36), (49, true, 22), (50, true, 22), (51, true, 22), (52, true, 36), (53, true, 54), (55, true, 22), (56, true, 22), (57, true, 22), (58, true, 90), (61, true, 72), (62, true, 18), (64, true, 22), (65, true, 900), (66, true, 198), (67, true, 22), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 22), (75, true, 90), (76, true, 22), (77, true, 22), (78, true, 22), (80, true, 99), (82, true, 99), (85, true, 22), (88, true, 99), (89, true, 90), (91, true, 22), (92, true, 22), (93, true, 22), (95, true, 90), (96, true, 22), (97, true, 22), (98, true, 22), (99, true, 90), (101, true, 90), (102, true, 22), (103, true, 99), (106, true, 99), (108, true, 22), (109, true, 99), (112, true, 90), (113, true, 22), (114, true, 22), (115, true, 22), (117, true, 90), (118, true, 22), (119, true, 22), (120, true, 22), (122, true, 90), (124, true, 90), (125, true, 22), (126, true, 121), (127, true, 121), (129, true, 55), (130, true, 72), (132, true, 18), (133, true, 99), (134, true, 99), (135, true, 99), (137, true, 22), (139, true, 297), (142, true, 90), (145, true, 90), (147, true, 22), (148, true, 90), (149, true, 90), (150, true, 22), (152, true, 90), (155, true, 90), (156, true, 9), (157, true, 220), (158, true, 220), (159, true, 220), (160, true, 220), (161, true, 922), (162, true, 198), (163, true, 22), (164, true, 900), (165, true, 220), (166, false, 1076), (167, true, 922), (168, true, 900), (169, false, 1054), (170, true, 427), (171, true, 922), (172, true, 768), (173, true, 922), (174, true, 900), (175, true, 922), (176, true, 121), (177, true, 900), (178, true, 198), (179, true, 900)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse286_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf573 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse286)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (4, true, 84), (5, true, 84), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 84), (11, true, 70), (23, true, 24), (35, true, 24), (40, true, 154), (42, true, 154), (45, true, 154), (48, true, 24), (54, true, 24), (59, true, 12), (60, true, 12), (63, true, 24), (74, true, 24), (79, true, 84), (80, true, 14), (81, true, 56), (82, true, 84), (83, true, 42), (84, true, 28), (86, true, 84), (87, true, 70), (90, true, 24), (94, true, 24), (99, true, 24), (100, true, 24), (103, true, 84), (104, true, 70), (105, true, 84), (106, true, 42), (107, true, 28), (109, true, 84), (110, true, 14), (111, true, 56), (112, true, 24), (116, true, 12), (117, true, 12), (121, true, 24), (123, true, 24), (128, true, 308), (131, true, 24), (136, true, 308), (138, true, 154), (140, true, 308), (141, true, 154), (143, true, 12), (144, true, 12), (146, true, 24), (148, true, 24), (149, true, 24), (151, true, 24), (153, true, 24), (154, true, 53), (157, true, 84), (158, true, 84), (161, true, 84), (162, true, 84), (164, true, 84), (165, true, 84), (168, true, 84), (170, false, 1778)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse286_subset r hr


end ProofLab.Erdos1011N41
