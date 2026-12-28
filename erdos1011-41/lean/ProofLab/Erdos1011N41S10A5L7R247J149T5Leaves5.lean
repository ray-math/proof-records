import ProofLab.Erdos1011N41S10A5L7R247J149T5Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse5)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (8, true, 10), (9, true, 10), (12, true, 10), (13, true, 10), (18, true, 2), (25, true, 5), (28, true, 2), (32, true, 5), (34, true, 5), (37, true, 2), (39, true, 2), (41, true, 2), (44, true, 2), (46, true, 4), (48, true, 8), (58, true, 10), (59, true, 5), (60, true, 10), (63, true, 40), (66, true, 5), (69, true, 2), (74, true, 5), (77, true, 5), (80, true, 5), (84, true, 2), (86, true, 2), (89, true, 2), (92, true, 2), (93, true, 2), (94, true, 6), (95, true, 4), (107, true, 5), (108, true, 2), (110, true, 2), (112, true, 5), (113, true, 10), (115, true, 2), (119, true, 2), (120, true, 12), (122, true, 5), (129, true, 10), (131, true, 5), (134, true, 5), (135, true, 5), (137, true, 5), (138, true, 5), (140, true, 2), (143, true, 2), (144, true, 12), (146, true, 2), (148, true, 6), (149, true, 6), (152, true, 2), (154, true, 12), (160, true, 2), (161, true, 10), (168, true, 2), (169, true, 3), (170, true, 10), (171, true, 10), (173, true, 8), (174, true, 10), (177, true, 5), (179, false, 40), (180, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse5)
    (cert := [(0, true, 63), (1, true, 6), (2, true, 60), (3, true, 18), (6, true, 21), (7, true, 21), (8, true, 63), (10, true, 42), (11, true, 60), (12, true, 60), (13, true, 39), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 20), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (26, true, 30), (27, true, 3), (28, true, 20), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 30), (33, true, 3), (34, true, 30), (35, true, 3), (36, true, 3), (37, true, 20), (38, true, 20), (40, true, 3), (42, true, 20), (43, true, 3), (45, true, 20), (46, true, 20), (47, true, 60), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 3), (61, true, 3), (62, true, 3), (64, true, 60), (65, true, 380), (67, true, 30), (68, true, 3), (70, true, 20), (71, true, 3), (72, true, 36), (73, true, 60), (74, true, 9), (75, true, 3), (76, true, 3), (77, true, 30), (78, true, 3), (79, true, 9), (81, true, 30), (82, true, 3), (83, true, 3), (85, true, 20), (87, true, 20), (88, true, 3), (90, true, 20), (91, true, 3), (92, true, 20), (94, true, 80), (96, true, 3), (97, true, 3), (98, true, 3), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 3), (106, true, 3), (107, true, 30), (109, true, 20), (110, true, 20), (111, true, 30), (113, true, 6), (114, true, 54), (116, true, 20), (117, true, 3), (118, true, 20), (121, true, 80), (123, true, 21), (124, true, 9), (125, true, 3), (126, true, 3), (127, true, 3), (128, true, 27), (129, true, 33), (130, true, 30), (132, true, 3), (133, true, 6), (134, true, 24), (135, true, 63), (136, true, 27), (139, true, 3), (141, true, 20), (142, true, 3), (143, true, 20), (145, true, 80), (147, true, 20), (148, true, 20), (149, true, 40), (150, true, 20), (151, true, 3), (153, true, 20), (155, true, 40), (156, true, 20), (157, true, 20), (158, true, 3), (159, true, 80), (162, true, 3), (163, true, 3), (164, true, 3), (165, true, 3), (166, true, 3), (167, true, 3), (168, true, 20), (169, true, 10), (170, true, 43), (171, true, 63), (172, true, 63), (173, true, 63), (174, true, 60), (175, true, 3), (177, true, 105), (178, true, 9), (179, true, 60), (183, false, 380)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
