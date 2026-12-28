import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse26)
    (cert := [(0, true, 324), (4, true, 367), (5, true, 161), (6, true, 211), (7, true, 252), (8, true, 127), (9, true, 379), (11, true, 14), (12, true, 367), (13, true, 367), (15, true, 55), (16, true, 12), (17, true, 12), (18, true, 38), (19, true, 17), (20, true, 12), (21, true, 55), (22, true, 55), (23, true, 12), (24, true, 67), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 12), (29, true, 55), (30, true, 156), (31, true, 12), (32, true, 67), (33, true, 12), (34, true, 67), (35, true, 156), (36, true, 67), (37, true, 156), (38, true, 12), (39, true, 12), (40, true, 55), (41, true, 12), (42, true, 12), (43, true, 312), (44, true, 12), (45, true, 4), (46, true, 63), (47, true, 12), (48, true, 12), (49, true, 67), (50, true, 12), (51, true, 67), (52, true, 12), (53, true, 12), (54, true, 206), (55, true, 367), (56, true, 379), (57, true, 367), (58, true, 12), (59, true, 367), (60, true, 367), (62, true, 12), (64, true, 1751), (66, true, 55), (67, true, 156), (68, true, 55), (69, true, 12), (70, true, 55), (71, true, 12), (72, true, 12), (73, true, 67), (74, true, 156), (75, true, 12), (77, true, 156), (78, true, 12), (79, true, 55), (80, true, 12), (81, true, 55), (82, true, 30), (83, true, 25), (84, true, 12), (85, true, 55), (86, true, 12), (88, true, 367), (89, true, 12), (90, true, 67), (91, true, 12), (92, true, 12), (93, true, 67), (94, true, 12), (95, true, 67), (96, true, 12), (97, true, 12), (98, true, 12), (99, true, 12), (100, true, 55), (102, true, 156), (103, true, 55), (104, true, 55), (105, true, 156), (106, true, 144), (108, true, 168), (109, true, 55), (110, true, 12), (111, true, 367), (114, true, 156), (115, true, 67), (116, true, 12), (117, true, 20), (118, true, 47), (120, true, 257), (121, true, 156), (122, true, 55), (124, true, 67), (125, true, 156), (127, true, 324), (128, true, 24), (129, true, 108), (130, true, 12), (131, true, 12), (132, true, 55), (133, true, 12), (135, true, 367), (136, true, 84), (137, true, 283), (138, true, 12), (140, true, 202), (141, true, 165), (142, true, 12), (143, true, 312), (145, true, 12), (146, true, 40), (147, true, 27), (148, true, 12), (149, true, 12), (150, true, 12), (151, true, 12), (152, true, 156), (153, true, 324), (154, true, 324), (155, true, 379), (156, true, 379), (157, true, 312), (158, true, 12), (159, true, 55), (160, true, 1319), (161, true, 734), (162, false, 1751)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse26)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (30, true, 1), (35, true, 1), (37, true, 1), (43, true, 2), (55, true, 2), (56, true, 2), (59, true, 2), (61, true, 2), (63, true, 4), (65, true, 2), (67, true, 1), (74, true, 1), (76, true, 1), (87, true, 2), (101, true, 1), (105, true, 1), (107, true, 2), (112, true, 2), (113, true, 1), (119, true, 1), (122, true, 1), (123, true, 1), (126, true, 1), (127, true, 1), (130, true, 2), (134, true, 2), (137, true, 2), (139, true, 2), (144, true, 2), (152, true, 1), (155, true, 2), (156, true, 2), (157, true, 2), (160, true, 4), (161, true, 4), (162, true, 2), (163, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse26_subset r hr


end ProofLab.Erdos1011N41
