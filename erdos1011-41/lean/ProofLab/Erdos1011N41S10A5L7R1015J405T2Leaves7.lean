import ProofLab.Erdos1011N41S10A5L7R1015J405T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1015J405t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], some (1 : Int), none⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1015J405t2_sparse7)
    (cert := [(0, true, 9), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 47), (5, true, 38), (6, true, 38), (7, true, 38), (8, true, 38), (9, true, 38), (11, true, 11), (12, true, 18), (13, true, 9), (14, true, 38), (16, true, 38), (18, true, 9), (23, true, 9), (24, true, 9), (25, true, 7), (26, true, 2), (27, true, 5), (28, true, 4), (31, true, 38), (32, true, 38), (36, true, 9), (37, true, 9), (39, true, 9), (40, true, 6), (41, true, 3), (43, true, 38), (49, true, 9), (50, true, 9), (55, true, 9), (58, true, 9), (59, true, 38), (60, true, 21), (61, true, 17), (65, true, 38), (67, true, 29), (70, true, 9), (71, true, 9), (72, true, 12), (73, true, 4), (74, true, 22), (75, true, 12), (76, true, 10), (77, true, 12), (79, true, 28), (80, true, 9), (81, true, 9), (82, true, 2), (83, true, 7), (93, true, 9), (95, true, 9), (96, true, 9), (99, true, 9), (101, true, 9), (102, true, 4), (103, true, 5), (105, true, 9), (106, true, 9), (118, true, 8), (119, true, 1), (120, true, 9), (122, true, 9), (123, true, 9), (124, true, 2), (126, true, 7), (129, true, 9), (130, true, 9), (132, true, 9), (139, true, 6), (140, true, 3), (141, true, 9), (143, true, 9), (145, true, 9), (147, true, 9), (148, true, 19), (149, true, 9), (150, true, 47), (151, true, 47), (152, true, 47), (153, true, 47), (154, true, 9), (155, true, 47), (156, true, 47), (157, true, 38), (158, true, 9), (162, true, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R1015J405t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1015J405t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1015 405 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(389, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1015J405t2_sparse7)
    (cert := [(0, true, 3250), (4, true, 780), (5, true, 2470), (6, true, 2470), (7, true, 2470), (8, true, 2470), (9, true, 2470), (10, true, 380), (12, true, 2070), (13, true, 400), (14, true, 2470), (15, true, 832), (16, true, 1206), (17, true, 432), (18, true, 400), (19, true, 380), (20, true, 380), (21, true, 380), (22, true, 380), (23, true, 400), (24, true, 400), (25, true, 400), (27, true, 400), (29, true, 2470), (30, true, 2470), (31, true, 380), (33, true, 380), (34, true, 380), (35, true, 380), (36, true, 400), (37, true, 400), (38, true, 400), (40, true, 400), (42, true, 2470), (44, true, 380), (45, true, 380), (46, true, 380), (47, true, 380), (48, true, 400), (51, true, 30), (52, true, 370), (53, true, 10), (54, true, 150), (56, true, 240), (57, true, 400), (59, true, 2470), (60, true, 2470), (62, true, 380), (63, true, 380), (64, true, 380), (65, true, 2470), (66, true, 380), (67, true, 800), (68, true, 438), (69, true, 832), (70, true, 400), (71, true, 400), (74, true, 2470), (75, true, 52), (77, true, 1696), (78, true, 394), (79, true, 432), (80, true, 400), (81, true, 400), (83, true, 400), (84, true, 380), (85, true, 380), (86, true, 380), (87, true, 380), (88, true, 380), (89, true, 380), (90, true, 190), (91, true, 190), (92, true, 380), (93, true, 400), (94, true, 120), (95, true, 280), (96, true, 150), (97, true, 250), (98, true, 400), (100, true, 400), (103, true, 400), (104, true, 70), (105, true, 330), (107, true, 400), (108, true, 380), (109, true, 380), (110, true, 380), (111, true, 380), (112, true, 380), (113, true, 380), (114, true, 380), (115, true, 150), (116, true, 100), (117, true, 130), (118, true, 400), (120, true, 400), (121, true, 400), (123, true, 400), (125, true, 400), (127, true, 140), (128, true, 260), (130, true, 400), (131, true, 400), (133, true, 380), (134, true, 380), (135, true, 380), (136, true, 380), (137, true, 380), (138, true, 400), (142, true, 400), (144, true, 400), (146, true, 400), (147, true, 400), (148, true, 1235), (149, true, 3250), (150, true, 3250), (151, true, 3250), (152, true, 3250), (153, true, 3250), (154, true, 3250), (155, true, 3250), (156, true, 3250), (157, true, 2470), (158, true, 400), (159, true, 380), (161, true, 4940)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R1015J405t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
