import ProofLab.Erdos1011N41S10A5L5R127J101T9Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t9_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 9 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 9 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t9_sparse0)
    (cert := [(0, true, 161), (1, true, 63), (2, true, 224), (3, true, 77), (4, true, 63), (5, true, 217), (6, true, 140), (7, true, 154), (8, true, 77), (9, true, 7), (10, true, 7), (11, true, 7), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 7), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 7), (22, true, 7), (23, true, 7), (24, true, 124), (25, true, 7), (26, true, 7), (27, true, 7), (28, true, 7), (29, true, 7), (30, true, 7), (31, true, 7), (32, true, 7), (33, true, 7), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 7), (38, true, 7), (39, true, 7), (40, true, 7), (41, true, 62), (42, true, 31), (43, true, 31), (44, true, 7), (45, true, 7), (46, true, 7), (47, true, 7), (48, true, 147), (49, true, 147), (50, true, 7), (51, true, 147), (52, true, 7), (53, true, 124), (54, true, 7), (55, true, 7), (56, true, 7), (57, true, 7), (58, true, 7), (59, true, 31), (60, true, 93), (61, true, 7), (62, true, 7), (63, true, 7), (64, true, 7), (65, true, 124), (66, true, 7), (67, true, 124), (68, true, 7), (69, true, 7), (70, true, 7), (71, true, 7), (72, true, 7), (73, true, 7), (74, true, 7), (75, true, 7), (76, true, 7), (77, true, 7), (78, true, 7), (79, true, 7), (80, true, 7), (81, true, 124), (82, true, 7), (83, true, 7), (84, true, 7), (85, true, 7), (86, true, 147), (87, true, 147), (88, true, 7), (89, true, 147), (90, true, 7), (91, true, 124), (92, true, 7), (93, true, 7), (94, true, 7), (95, true, 7), (96, true, 7), (97, true, 62), (98, true, 62), (99, true, 7), (100, true, 7), (101, true, 7), (102, true, 7), (103, true, 124), (104, true, 7), (105, true, 124), (106, true, 7), (107, true, 70), (108, true, 70), (109, true, 7), (110, true, 77), (111, true, 70), (112, true, 7), (113, true, 70), (114, true, 77), (115, true, 7), (116, true, 31), (117, true, 93), (118, true, 7), (119, true, 7), (120, true, 7), (121, true, 7), (122, true, 7), (123, true, 124), (124, true, 7), (125, true, 7), (126, true, 7), (127, true, 7), (128, true, 62), (129, true, 62), (130, true, 7), (131, true, 124), (132, true, 7), (133, true, 217), (134, true, 7), (135, true, 217), (136, true, 93), (137, true, 31), (138, true, 70), (139, true, 140), (140, true, 7), (141, true, 224), (142, true, 7), (143, true, 224), (144, true, 7), (145, true, 210), (146, true, 31), (147, true, 93), (148, true, 7), (149, true, 93), (150, true, 31), (151, true, 7), (152, true, 124), (153, true, 7), (154, true, 124), (155, true, 7), (156, true, 93), (157, true, 31), (158, true, 62), (159, true, 85), (160, true, 224), (161, true, 224), (162, true, 224), (163, true, 224), (164, true, 224), (165, true, 217), (166, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J101t9_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
