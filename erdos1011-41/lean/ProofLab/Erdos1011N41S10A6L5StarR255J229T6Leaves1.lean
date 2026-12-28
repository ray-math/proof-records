import ProofLab.Erdos1011N41S10A6L5StarR255J229T6Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse1)
    (cert := [(0, true, 240), (3, true, 240), (6, true, 80), (7, true, 60), (8, true, 70), (9, true, 230), (10, true, 150), (11, true, 170), (12, true, 160), (13, true, 230), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 128), (22, true, 128), (23, true, 10), (24, true, 26), (25, true, 128), (26, true, 26), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 230), (59, true, 10), (60, true, 10), (61, true, 10), (62, true, 10), (67, true, 230), (68, true, 128), (69, true, 128), (70, true, 10), (71, true, 26), (72, true, 542), (73, true, 462), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (103, true, 10), (104, true, 10), (106, true, 230), (108, true, 10), (109, true, 10), (110, true, 10), (111, true, 10), (112, true, 76), (113, true, 282), (115, true, 102), (116, true, 102), (117, true, 154), (118, true, 10), (120, true, 256), (121, true, 112), (122, true, 160), (123, true, 86), (125, true, 256), (126, true, 10), (127, true, 10), (128, true, 10), (129, true, 10), (130, true, 10), (131, true, 10), (132, true, 10), (133, true, 10), (134, true, 10), (135, true, 10), (136, true, 10), (141, true, 230), (142, true, 10), (143, true, 10), (144, true, 10), (145, true, 10), (146, true, 10), (147, true, 10), (148, true, 10), (149, true, 10), (150, true, 10), (151, true, 10), (152, true, 230), (154, true, 10), (155, true, 10), (156, true, 10), (157, true, 10), (158, true, 10), (160, true, 230), (161, true, 10), (162, true, 10), (163, true, 10), (164, true, 10), (165, true, 230), (167, true, 10), (169, true, 230), (170, true, 10), (171, true, 13), (172, true, 102), (174, true, 240), (175, true, 240), (176, true, 240), (177, true, 240), (178, true, 240), (179, true, 240), (180, true, 240), (181, true, 240), (182, true, 240), (183, true, 230), (184, true, 10), (185, true, 414), (186, false, 488), (188, true, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t6_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 6 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t6_sparse1)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (4, true, 70), (5, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (21, true, 35), (22, true, 35), (25, true, 35), (58, true, 60), (63, true, 70), (64, true, 70), (65, true, 70), (66, true, 70), (68, true, 35), (69, true, 35), (72, true, 35), (105, true, 50), (107, true, 10), (112, true, 42), (113, true, 42), (114, true, 21), (115, true, 35), (116, true, 35), (117, true, 35), (119, true, 70), (121, true, 42), (122, true, 42), (123, true, 21), (124, true, 7), (125, true, 77), (137, true, 10), (138, true, 20), (139, true, 10), (140, true, 10), (141, true, 10), (153, true, 60), (159, true, 60), (166, true, 60), (168, true, 60), (172, true, 25), (173, true, 10), (175, true, 70), (176, true, 70), (177, true, 70), (180, true, 70), (181, true, 70), (182, true, 70), (187, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
