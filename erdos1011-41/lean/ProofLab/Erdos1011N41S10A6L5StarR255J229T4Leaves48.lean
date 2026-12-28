import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse48

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse48)
    (cert := [(0, true, 100), (3, true, 61), (6, true, 104), (10, true, 14), (11, true, 10), (12, true, 14), (13, true, 10), (14, true, 14), (15, true, 10), (16, true, 14), (17, true, 10), (18, true, 8), (19, true, 6), (20, true, 10), (21, true, 2), (22, true, 12), (23, true, 10), (24, true, 14), (25, true, 10), (26, true, 45), (27, true, 45), (28, true, 24), (29, true, 45), (30, true, 10), (31, true, 24), (32, true, 10), (33, true, 10), (34, true, 24), (35, true, 10), (36, true, 10), (37, true, 24), (38, true, 10), (39, true, 10), (40, true, 24), (41, true, 10), (42, true, 10), (43, true, 24), (44, true, 10), (45, true, 10), (46, true, 4), (47, true, 20), (48, true, 10), (49, true, 90), (50, true, 10), (51, true, 24), (52, true, 10), (53, true, 104), (54, true, 104), (55, true, 104), (56, true, 104), (57, true, 104), (58, true, 104), (59, true, 104), (60, true, 996), (62, true, 45), (64, true, 14), (65, true, 45), (66, true, 10), (67, true, 45), (68, true, 10), (69, true, 14), (70, true, 14), (71, true, 10), (72, true, 24), (73, true, 10), (74, true, 14), (75, true, 14), (76, true, 10), (77, true, 24), (78, true, 10), (79, true, 14), (80, true, 14), (81, true, 10), (82, true, 24), (83, true, 10), (84, true, 14), (85, true, 14), (86, true, 10), (87, true, 24), (88, true, 10), (89, true, 14), (90, true, 14), (91, true, 10), (92, true, 24), (93, true, 10), (94, true, 14), (95, true, 14), (96, true, 2), (97, true, 8), (98, true, 24), (99, true, 10), (100, true, 14), (101, true, 104), (103, true, 10), (104, true, 24), (105, true, 10), (106, true, 14), (107, true, 55), (108, true, 22), (109, true, 58), (110, true, 14), (111, true, 45), (112, true, 59), (113, true, 31), (114, true, 24), (115, true, 43), (116, true, 47), (117, true, 69), (118, true, 55), (119, true, 11), (121, true, 90), (122, true, 14), (123, true, 14), (124, true, 10), (125, true, 24), (126, true, 10), (127, true, 14), (128, true, 14), (129, true, 10), (130, true, 24), (131, true, 10), (132, true, 14), (133, true, 104), (135, true, 10), (136, true, 24), (137, true, 10), (138, true, 14), (139, true, 14), (140, true, 10), (141, true, 24), (142, true, 10), (143, true, 14), (144, true, 104), (146, true, 10), (147, true, 24), (148, true, 10), (149, true, 14), (150, true, 104), (152, true, 10), (153, true, 24), (154, true, 10), (155, true, 74), (156, true, 30), (158, true, 76), (160, true, 14), (161, true, 10), (162, true, 45), (163, true, 100), (164, true, 100), (165, true, 100), (166, true, 114), (167, true, 114), (168, true, 114), (169, true, 114), (170, true, 114), (171, true, 114), (172, true, 90), (173, true, 10), (174, true, 14), (176, true, 10), (177, true, 728), (178, false, 996)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse48_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse48)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (26, true, 5), (27, true, 5), (29, true, 5), (49, true, 10), (53, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (61, true, 10), (62, true, 5), (63, true, 20), (65, true, 5), (67, true, 5), (102, true, 10), (107, true, 6), (108, true, 6), (109, true, 3), (111, true, 5), (112, true, 5), (113, true, 5), (115, true, 10), (117, true, 6), (118, true, 6), (119, true, 3), (120, true, 1), (121, true, 11), (134, true, 10), (145, true, 10), (151, true, 10), (157, true, 10), (159, true, 10), (162, true, 5), (164, true, 10), (165, true, 10), (166, true, 10), (169, true, 10), (170, true, 10), (171, true, 10), (172, true, 10), (177, true, 40), (178, true, 10), (179, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse48_subset r hr


end ProofLab.Erdos1011N41
