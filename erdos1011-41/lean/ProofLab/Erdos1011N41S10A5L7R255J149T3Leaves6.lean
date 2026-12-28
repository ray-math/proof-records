import ProofLab.Erdos1011N41S10A5L7R255J149T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse6)
    (cert := [(0, true, 1296), (2, true, 740), (3, true, 778), (4, true, 1222), (5, true, 776), (7, true, 556), (8, true, 222), (9, true, 1296), (11, true, 112), (12, true, 446), (13, true, 1222), (15, true, 1222), (16, true, 1000), (17, true, 74), (18, true, 74), (20, true, 74), (22, true, 74), (23, true, 74), (25, true, 74), (26, true, 74), (29, true, 74), (30, true, 74), (31, true, 188), (32, true, 188), (34, true, 74), (35, true, 188), (36, true, 74), (37, true, 74), (39, true, 74), (40, true, 74), (42, true, 188), (43, true, 74), (44, true, 74), (47, true, 74), (48, true, 74), (49, true, 1222), (51, true, 74), (52, true, 74), (53, true, 74), (54, true, 74), (56, true, 74), (57, true, 74), (58, true, 74), (61, true, 74), (62, true, 74), (65, true, 74), (66, true, 74), (67, true, 1222), (68, true, 188), (69, true, 1222), (70, true, 188), (72, true, 74), (73, true, 188), (74, true, 74), (75, true, 74), (77, true, 74), (78, true, 74), (80, true, 188), (81, true, 74), (82, true, 74), (86, true, 74), (87, true, 74), (88, true, 1222), (89, true, 74), (90, true, 74), (91, true, 74), (92, true, 74), (93, true, 38), (94, true, 36), (95, true, 74), (97, true, 74), (99, true, 74), (100, true, 36), (101, true, 38), (104, true, 74), (105, true, 74), (106, true, 376), (107, true, 1034), (109, true, 1108), (111, true, 302), (113, true, 376), (115, true, 74), (116, true, 1222), (118, true, 376), (119, true, 1034), (120, true, 74), (121, true, 94), (122, true, 282), (123, true, 74), (125, true, 74), (127, true, 376), (129, true, 74), (131, true, 188), (133, true, 1108), (135, true, 302), (140, true, 1296), (141, true, 1108), (142, true, 1108), (143, true, 692), (144, true, 188), (146, true, 74), (147, true, 74), (149, true, 1222), (153, true, 74), (155, true, 1222), (156, true, 74), (158, true, 1222), (159, true, 74), (160, true, 74), (161, true, 74), (162, true, 74), (163, true, 74), (164, true, 74), (166, true, 188), (167, true, 423), (168, true, 518), (169, true, 1296), (170, true, 1184), (171, true, 1296), (172, true, 1222), (173, true, 74), (175, true, 1222), (176, true, 1222), (177, false, 376), (178, true, 3828)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse6)
    (cert := [(0, true, 248), (1, true, 24), (2, true, 24), (3, true, 164), (4, true, 234), (6, true, 62), (7, true, 210), (9, true, 248), (10, true, 84), (12, true, 150), (13, true, 248), (14, true, 42), (15, true, 234), (16, true, 192), (19, true, 14), (21, true, 14), (24, true, 14), (27, true, 14), (28, true, 14), (31, true, 36), (32, true, 36), (33, true, 14), (35, true, 36), (36, true, 14), (37, true, 14), (38, true, 14), (41, true, 14), (42, true, 36), (45, true, 14), (46, true, 14), (47, true, 14), (50, true, 234), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (55, true, 14), (57, true, 14), (59, true, 14), (60, true, 14), (63, true, 14), (64, true, 14), (67, true, 234), (68, true, 36), (69, true, 234), (70, true, 36), (71, true, 14), (73, true, 36), (74, true, 14), (75, true, 14), (76, true, 14), (79, true, 14), (80, true, 36), (83, true, 14), (84, true, 14), (85, true, 14), (88, true, 234), (89, true, 14), (90, true, 14), (91, true, 14), (92, true, 14), (93, true, 14), (95, true, 14), (96, true, 14), (98, true, 4), (99, true, 10), (102, true, 14), (103, true, 14), (107, true, 22), (108, true, 248), (109, true, 198), (110, true, 72), (112, true, 14), (114, true, 72), (117, true, 234), (118, true, 126), (119, true, 144), (120, true, 14), (122, true, 72), (123, true, 14), (124, true, 14), (126, true, 18), (128, true, 54), (130, true, 14), (132, true, 36), (133, true, 58), (134, true, 212), (136, true, 248), (137, true, 212), (138, true, 190), (139, true, 154), (140, true, 72), (145, true, 36), (148, true, 234), (150, true, 14), (151, true, 14), (152, true, 14), (154, true, 234), (157, true, 234), (159, true, 14), (160, true, 14), (161, true, 14), (162, true, 14), (163, true, 14), (165, true, 14), (166, true, 36), (167, true, 81), (168, true, 60), (169, true, 248), (170, true, 186), (171, true, 248), (172, true, 234), (174, true, 14), (175, true, 234), (176, true, 234), (177, true, 732)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse6_subset r hr


end ProofLab.Erdos1011N41
