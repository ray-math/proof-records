import ProofLab.Erdos1011N41S10A5L7R1015J405T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1015J405t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1015J405t2_sparse6)
    (cert := [(0, true, 130), (1, true, 34), (2, true, 36), (3, true, 130), (4, true, 98), (5, true, 98), (6, true, 82), (7, true, 98), (8, true, 98), (9, true, 16), (11, true, 98), (13, true, 98), (14, true, 32), (15, true, 50), (16, true, 16), (17, true, 16), (18, true, 16), (19, true, 16), (20, true, 16), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 16), (27, true, 16), (28, true, 102), (29, true, 4), (30, true, 16), (31, true, 16), (32, true, 16), (33, true, 14), (34, true, 2), (36, true, 16), (38, true, 16), (39, true, 16), (41, true, 98), (43, true, 16), (44, true, 16), (45, true, 16), (46, true, 8), (47, true, 4), (48, true, 4), (49, true, 16), (50, true, 16), (51, true, 16), (54, true, 16), (55, true, 58), (57, true, 98), (58, true, 66), (59, true, 32), (60, true, 16), (62, true, 16), (63, true, 16), (64, true, 98), (65, true, 16), (68, true, 20), (69, true, 46), (70, true, 16), (71, true, 16), (73, true, 16), (74, true, 98), (75, true, 64), (76, true, 18), (77, true, 16), (78, true, 16), (79, true, 2), (80, true, 14), (81, true, 12), (82, true, 4), (83, true, 98), (84, true, 16), (86, true, 16), (87, true, 16), (89, true, 16), (91, true, 14), (92, true, 2), (93, true, 16), (95, true, 16), (97, true, 2), (98, true, 14), (99, true, 16), (101, true, 16), (102, true, 16), (104, true, 16), (105, true, 16), (106, true, 16), (107, true, 16), (108, true, 16), (110, true, 16), (112, true, 16), (113, true, 16), (114, true, 16), (116, true, 16), (117, true, 16), (119, true, 16), (121, true, 16), (122, true, 16), (124, true, 16), (125, true, 16), (127, true, 16), (130, true, 16), (131, true, 16), (132, true, 16), (133, true, 16), (136, true, 16), (137, true, 16), (138, true, 16), (140, true, 16), (143, true, 16), (144, true, 16), (146, true, 16), (147, true, 16), (150, true, 14), (151, true, 2), (152, true, 16), (154, true, 49), (155, true, 96), (156, true, 130), (157, true, 130), (158, true, 130), (159, true, 130), (160, true, 32), (161, true, 130), (162, true, 130), (163, true, 62), (164, true, 16), (165, true, 16), (166, true, 102), (168, false, 20), (169, false, 58), (170, true, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R1015J405t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1015J405t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1015J405t2_sparse6)
    (cert := [(0, true, 154), (1, true, 64), (2, true, 38), (3, true, 154), (4, true, 100), (5, true, 118), (6, true, 118), (7, true, 118), (8, true, 118), (9, true, 18), (10, true, 40), (11, true, 56), (12, true, 22), (13, true, 118), (15, true, 100), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 18), (23, true, 18), (24, true, 18), (26, true, 18), (27, true, 18), (28, true, 118), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (35, true, 18), (37, true, 2), (38, true, 16), (39, true, 18), (40, true, 90), (42, true, 28), (43, true, 18), (44, true, 18), (45, true, 18), (46, true, 8), (48, true, 10), (49, true, 18), (50, true, 18), (52, true, 10), (53, true, 8), (54, true, 18), (56, true, 118), (57, true, 118), (58, true, 78), (59, true, 40), (60, true, 18), (61, true, 18), (63, true, 18), (64, true, 118), (66, true, 18), (67, true, 4), (68, true, 84), (69, true, 16), (71, true, 22), (72, true, 18), (74, true, 118), (75, true, 36), (76, true, 64), (77, true, 18), (78, true, 18), (79, true, 10), (80, true, 8), (82, true, 18), (85, true, 18), (86, true, 18), (87, true, 10), (88, true, 8), (90, true, 18), (91, true, 8), (92, true, 10), (94, true, 18), (96, true, 18), (98, true, 18), (100, true, 18), (101, true, 18), (103, true, 18), (104, true, 18), (105, true, 18), (106, true, 18), (107, true, 18), (108, true, 16), (109, true, 2), (110, true, 18), (111, true, 18), (113, true, 18), (115, true, 18), (116, true, 18), (118, true, 18), (119, true, 18), (120, true, 18), (122, true, 18), (123, true, 18), (126, true, 18), (128, true, 18), (129, true, 18), (131, true, 18), (132, true, 18), (134, true, 8), (135, true, 10), (136, true, 18), (137, true, 18), (139, true, 18), (141, true, 18), (142, true, 18), (144, true, 18), (145, true, 18), (148, true, 18), (149, true, 18), (152, true, 14), (153, true, 4), (154, true, 59), (156, true, 154), (157, true, 154), (158, true, 154), (159, true, 154), (160, true, 154), (161, true, 126), (162, true, 154), (163, true, 80), (164, true, 18), (165, true, 18), (166, true, 118), (168, false, 18), (169, true, 118)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R1015J405t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
