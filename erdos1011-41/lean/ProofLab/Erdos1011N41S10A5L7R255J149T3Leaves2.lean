import ProofLab.Erdos1011N41S10A5L7R255J149T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse2)
    (cert := [(3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (11, true, 1), (12, true, 1), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (52, true, 1), (53, true, 1), (70, true, 1), (72, true, 1), (74, true, 1), (78, true, 1), (86, true, 7), (94, true, 2), (108, true, 1), (109, true, 1), (111, true, 1), (112, true, 1), (115, true, 1), (116, true, 1), (117, true, 1), (118, true, 1), (125, true, 1), (126, true, 1), (135, true, 2), (141, true, 2), (145, true, 2), (157, true, 1), (161, true, 1), (162, true, 1), (165, true, 1), (166, true, 1), (169, true, 1), (172, true, 1), (173, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(889, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(889, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse2)
    (cert := [(0, true, 7808), (1, true, 6903), (2, true, 6143), (6, true, 981), (7, true, 5998), (8, true, 1741), (9, true, 7884), (10, true, 2632), (13, true, 6599), (14, true, 7884), (15, true, 778), (17, true, 304), (18, true, 7055), (19, true, 6751), (20, true, 19), (21, true, 76), (22, true, 829), (23, true, 76), (24, true, 76), (25, true, 76), (26, true, 76), (27, true, 829), (28, true, 829), (29, true, 673), (30, true, 156), (31, true, 829), (32, true, 1176), (33, true, 1176), (34, true, 76), (35, true, 1176), (36, true, 76), (37, true, 76), (38, true, 1176), (39, true, 76), (40, true, 829), (41, true, 76), (42, true, 76), (43, true, 829), (44, true, 905), (45, true, 829), (46, true, 76), (47, true, 76), (48, true, 76), (49, true, 76), (50, true, 76), (51, true, 6998), (54, true, 76), (55, true, 76), (56, true, 76), (57, true, 76), (58, true, 76), (59, true, 76), (60, true, 76), (61, true, 76), (62, true, 829), (63, true, 905), (64, true, 829), (65, true, 905), (66, true, 905), (67, true, 829), (68, true, 905), (69, true, 829), (70, true, 886), (71, true, 1176), (72, true, 15982), (73, true, 1176), (74, true, 7808), (75, true, 76), (76, true, 1176), (77, true, 5803), (78, true, 5803), (79, true, 76), (80, true, 1176), (81, true, 905), (82, true, 8174), (83, true, 905), (84, true, 905), (85, true, 905), (87, true, 7808), (88, true, 76), (89, true, 76), (90, true, 76), (91, true, 76), (92, true, 76), (93, true, 6998), (95, true, 76), (96, true, 76), (97, true, 76), (98, true, 76), (99, true, 76), (100, true, 76), (101, true, 76), (102, true, 76), (103, true, 905), (104, true, 905), (105, true, 905), (106, true, 485), (107, true, 420), (108, true, 6632), (110, true, 1542), (111, true, 4280), (112, true, 3894), (113, true, 2352), (114, true, 76), (117, true, 6632), (118, true, 1542), (119, true, 2352), (120, true, 76), (121, true, 76), (122, true, 1909), (123, true, 443), (124, true, 1176), (126, true, 9003), (127, true, 829), (128, true, 2081), (129, true, 829), (130, true, 905), (131, true, 829), (132, true, 76), (133, true, 38), (134, true, 6960), (136, true, 76), (137, true, 76), (138, true, 76), (139, true, 19), (140, true, 6979), (142, true, 76), (143, true, 19), (144, true, 6979), (146, true, 76), (147, true, 76), (148, true, 76), (149, true, 76), (150, true, 76), (151, true, 829), (152, true, 905), (153, true, 829), (154, true, 905), (155, true, 829), (156, true, 1176), (157, true, 2323), (158, true, 7808), (159, true, 7808), (160, true, 7884), (161, true, 7106), (162, true, 6979), (163, true, 829), (164, true, 76), (165, true, 886), (166, true, 15982), (167, false, 3257), (168, false, 3257), (169, true, 11606), (170, false, 8174), (171, false, 76), (172, true, 7808), (173, true, 7808), (174, false, 6998)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
