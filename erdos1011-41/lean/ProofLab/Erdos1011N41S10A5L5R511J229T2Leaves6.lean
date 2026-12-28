import ProofLab.Erdos1011N41S10A5L5R511J229T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(470, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(470, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t2_sparse6)
    (cert := [(0, true, 330), (1, true, 150), (2, true, 30), (3, true, 430), (4, true, 430), (5, true, 430), (6, true, 390), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 40), (19, true, 430), (20, true, 10), (21, true, 30), (22, true, 20), (23, true, 20), (24, true, 40), (25, true, 40), (26, true, 40), (27, true, 40), (28, true, 40), (29, true, 40), (30, true, 40), (31, true, 40), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 40), (36, true, 40), (37, true, 40), (38, true, 40), (45, true, 430), (46, true, 40), (47, true, 40), (48, true, 40), (49, true, 40), (50, true, 40), (51, true, 40), (52, true, 40), (53, true, 40), (54, true, 40), (55, true, 40), (56, true, 40), (57, true, 40), (58, true, 40), (59, true, 40), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 40), (64, true, 40), (65, true, 40), (66, true, 1290), (67, true, 430), (68, true, 430), (69, true, 40), (70, true, 430), (71, true, 430), (72, true, 158), (73, true, 156), (74, true, 116), (75, true, 40), (76, true, 40), (77, true, 40), (78, true, 40), (79, true, 40), (80, true, 10), (81, true, 30), (82, true, 40), (83, true, 40), (84, true, 40), (85, true, 40), (86, true, 40), (87, true, 40), (88, true, 40), (89, true, 430), (90, true, 40), (91, true, 40), (92, true, 40), (93, true, 40), (94, true, 40), (95, true, 40), (96, true, 40), (97, true, 40), (98, true, 40), (99, true, 40), (100, true, 40), (101, true, 40), (102, true, 430), (103, true, 10), (104, true, 30), (105, true, 40), (106, true, 40), (107, true, 40), (108, true, 40), (109, true, 40), (110, true, 430), (111, true, 40), (112, true, 40), (113, true, 40), (114, true, 40), (115, true, 40), (116, true, 40), (117, true, 430), (118, true, 230), (119, true, 70), (120, true, 130), (121, true, 40), (122, true, 40), (123, true, 430), (124, true, 276), (125, true, 154), (126, true, 430), (127, true, 40), (128, true, 40), (129, true, 310), (130, true, 40), (131, true, 40), (132, true, 430), (133, true, 76), (134, true, 388), (135, true, 116), (136, true, 2), (137, true, 40), (138, true, 40), (139, true, 40), (140, true, 40), (141, true, 40), (142, true, 40), (143, true, 40), (144, true, 40), (145, true, 40), (146, true, 40), (147, true, 40), (148, true, 40), (149, true, 40), (150, true, 30), (151, true, 10), (152, true, 40), (153, true, 40), (154, true, 40), (155, true, 40), (156, true, 40), (157, true, 40), (158, true, 40), (159, true, 40), (160, true, 40), (161, true, 30), (162, true, 10), (163, true, 40), (164, true, 215), (165, true, 510), (166, true, 510), (167, true, 510), (168, true, 510), (169, true, 510), (170, true, 80), (171, true, 510), (172, true, 510), (173, true, 510), (174, true, 430), (175, true, 40), (176, true, 40), (177, false, 1290), (178, false, 40), (179, false, 40), (180, false, 40), (181, false, 40), (182, false, 40), (183, true, 430)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(470, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(461, (1 : Int))], some (1 : Int), none⟩, ⟨[(462, (1 : Int))], some (1 : Int), none⟩, ⟨[(468, (1 : Int))], some (1 : Int), none⟩, ⟨[(470, (1 : Int))], some (1 : Int), none⟩, ⟨[(472, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t2_sparse6)
    (cert := [(39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (171, true, 1), (180, false, 1), (182, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
