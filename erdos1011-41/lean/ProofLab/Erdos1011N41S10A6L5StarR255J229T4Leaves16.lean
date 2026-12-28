import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse16)
    (cert := [(0, true, 286), (3, true, 132), (5, true, 132), (6, true, 132), (7, true, 132), (8, true, 132), (9, true, 132), (11, true, 5), (12, true, 127), (13, true, 127), (14, true, 132), (15, true, 22), (16, true, 132), (17, true, 22), (18, true, 154), (19, true, 154), (20, true, 154), (21, true, 154), (22, true, 10), (24, true, 154), (25, true, 66), (26, true, 66), (27, true, 132), (28, true, 22), (29, true, 66), (30, true, 154), (31, true, 154), (32, true, 154), (33, true, 154), (34, true, 154), (35, true, 154), (36, true, 10), (38, true, 154), (39, true, 154), (40, true, 154), (41, true, 154), (42, true, 154), (43, true, 154), (44, true, 10), (46, true, 154), (47, true, 154), (48, true, 154), (49, true, 10), (51, true, 154), (52, true, 154), (53, true, 154), (54, true, 10), (56, true, 10), (58, true, 90), (59, true, 52), (61, true, 154), (63, true, 154), (64, true, 154), (65, true, 986), (66, true, 66), (67, true, 66), (68, true, 154), (69, true, 66), (70, true, 286), (71, true, 220), (72, true, 220), (73, true, 154), (74, true, 154), (75, true, 154), (76, true, 154), (77, true, 154), (78, true, 154), (79, true, 10), (80, true, 154), (81, true, 154), (82, true, 154), (83, true, 154), (84, true, 154), (85, true, 132), (86, true, 22), (87, true, 10), (88, true, 154), (89, true, 154), (90, true, 154), (91, true, 10), (92, true, 154), (93, true, 154), (94, true, 154), (95, true, 10), (96, true, 10), (97, true, 142), (98, true, 154), (100, true, 154), (101, true, 154), (103, true, 198), (108, true, 198), (109, true, 154), (112, true, 66), (113, true, 66), (114, true, 110), (116, true, 88), (118, true, 22), (119, true, 110), (120, true, 10), (122, true, 154), (123, true, 154), (124, true, 154), (125, true, 10), (126, true, 154), (127, true, 154), (128, true, 154), (129, true, 10), (131, true, 10), (133, true, 142), (135, true, 154), (137, true, 154), (138, true, 154), (140, true, 10), (141, true, 154), (142, true, 154), (143, true, 154), (144, true, 10), (146, true, 10), (148, true, 142), (150, true, 154), (152, true, 154), (153, true, 154), (155, true, 10), (156, true, 10), (159, true, 142), (160, true, 154), (162, true, 154), (163, true, 154), (166, true, 5), (167, true, 5), (168, true, 142), (171, true, 20), (172, true, 122), (175, true, 154), (178, true, 10), (179, true, 56), (180, true, 286), (181, true, 286), (182, true, 286), (183, true, 286), (184, true, 276), (185, true, 286), (186, true, 286), (187, true, 286), (188, true, 286), (189, true, 132), (190, true, 154), (192, true, 726), (194, false, 986), (195, false, 3564), (196, false, 2640), (197, false, 3872)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse16)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 5), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (23, true, 10), (25, true, 5), (26, true, 5), (29, true, 5), (37, true, 10), (45, true, 10), (50, true, 10), (55, true, 10), (57, true, 10), (60, true, 20), (62, true, 5), (65, true, 90), (66, true, 5), (67, true, 5), (69, true, 5), (79, true, 10), (87, true, 10), (91, true, 10), (95, true, 10), (96, true, 10), (97, true, 20), (99, true, 5), (102, true, 5), (103, true, 6), (104, true, 6), (105, true, 3), (106, true, 6), (107, true, 6), (108, true, 3), (110, true, 1), (111, true, 11), (114, true, 5), (115, true, 5), (116, true, 5), (117, true, 10), (121, true, 10), (125, true, 10), (130, true, 10), (132, true, 10), (134, true, 20), (136, true, 5), (139, true, 5), (140, true, 10), (145, true, 10), (147, true, 10), (149, true, 20), (151, true, 5), (154, true, 5), (155, true, 10), (157, true, 10), (158, true, 10), (159, true, 10), (161, true, 5), (164, true, 5), (165, true, 10), (169, true, 20), (170, true, 5), (173, true, 20), (174, true, 5), (176, true, 5), (177, true, 5), (181, true, 10), (183, true, 10), (184, true, 5), (185, true, 10), (186, true, 10), (187, true, 10), (189, true, 10), (193, false, 5), (194, false, 90), (195, false, 15), (196, false, 5), (197, true, 10), (198, false, 225)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse16_subset r hr


end ProofLab.Erdos1011N41
