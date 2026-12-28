import ProofLab.Erdos1011N41S10A5L5R1021J229T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R1021J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R1021J229t2_sparse5)
    (cert := [(0, true, 135), (1, true, 18), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 13), (9, true, 14), (10, true, 13), (11, true, 14), (12, true, 13), (13, true, 14), (14, true, 13), (15, true, 14), (16, true, 13), (17, true, 14), (18, true, 13), (19, true, 14), (20, true, 126), (21, true, 13), (22, true, 14), (23, true, 126), (24, true, 13), (25, true, 126), (26, true, 126), (27, true, 14), (28, true, 13), (29, true, 13), (30, true, 13), (31, true, 14), (32, true, 14), (33, true, 14), (34, true, 13), (35, true, 13), (36, true, 13), (37, true, 14), (38, true, 14), (39, true, 14), (40, true, 13), (41, true, 13), (42, true, 8), (43, true, 5), (44, true, 14), (45, true, 14), (46, true, 14), (47, true, 13), (48, true, 13), (49, true, 13), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 13), (54, true, 13), (55, true, 13), (56, true, 14), (57, true, 14), (58, true, 14), (59, true, 13), (60, true, 13), (61, true, 4), (62, true, 9), (63, true, 14), (64, true, 14), (65, true, 14), (66, true, 13), (67, true, 14), (68, true, 126), (69, true, 126), (70, true, 13), (71, true, 32), (72, true, 94), (73, true, 13), (74, true, 113), (75, true, 14), (76, true, 13), (77, true, 13), (78, true, 13), (79, true, 14), (80, true, 14), (81, true, 14), (82, true, 13), (83, true, 13), (84, true, 13), (85, true, 14), (86, true, 14), (87, true, 14), (88, true, 13), (89, true, 13), (90, true, 13), (91, true, 14), (92, true, 14), (93, true, 14), (94, true, 13), (95, true, 13), (96, true, 13), (97, true, 14), (98, true, 14), (99, true, 14), (100, true, 13), (101, true, 13), (102, true, 13), (103, true, 14), (104, true, 14), (105, true, 14), (106, true, 13), (107, true, 13), (108, true, 13), (109, true, 14), (110, true, 14), (111, true, 14), (112, true, 9), (113, true, 4), (114, true, 14), (115, true, 45), (116, true, 81), (117, true, 13), (118, true, 18), (119, true, 32), (120, true, 64), (121, true, 48), (122, true, 45), (123, true, 13), (124, true, 26), (125, true, 42), (126, true, 14), (127, true, 13), (128, true, 13), (129, true, 4), (130, true, 9), (131, true, 14), (132, true, 14), (133, true, 14), (134, true, 13), (135, true, 13), (136, true, 13), (137, true, 14), (138, true, 5), (139, true, 9), (140, true, 14), (141, true, 13), (142, true, 14), (143, true, 13), (144, true, 4), (145, true, 9), (146, true, 13), (147, true, 14), (148, true, 14), (149, true, 14), (150, true, 5), (151, true, 8), (152, true, 14), (153, true, 13), (154, true, 12), (155, true, 2), (156, true, 63), (157, true, 153), (158, true, 153), (159, true, 153), (160, true, 153), (161, true, 153), (162, true, 153), (163, true, 153), (164, true, 27), (165, true, 153), (166, true, 126), (167, true, 14), (168, true, 13), (169, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
