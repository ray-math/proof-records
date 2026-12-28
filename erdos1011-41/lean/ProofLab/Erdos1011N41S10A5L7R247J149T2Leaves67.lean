import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse67

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf134 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse67)
    (cert := [(0, true, 3052), (4, true, 628), (6, true, 314), (9, true, 3052), (11, true, 3366), (12, true, 3052), (14, true, 314), (15, true, 314), (16, true, 232), (17, true, 232), (18, true, 232), (19, true, 82), (20, true, 314), (21, true, 232), (22, true, 82), (23, true, 82), (24, true, 82), (25, true, 314), (26, true, 314), (27, true, 2738), (28, true, 314), (29, true, 314), (30, true, 314), (31, true, 314), (32, true, 314), (33, true, 2738), (34, true, 314), (35, true, 3052), (38, true, 314), (39, true, 82), (40, true, 82), (41, true, 314), (42, true, 82), (43, true, 314), (44, true, 2582), (45, true, 82), (46, true, 314), (47, true, 82), (48, true, 82), (49, true, 314), (50, true, 82), (51, true, 286), (52, true, 28), (53, true, 82), (54, true, 82), (55, true, 3366), (56, true, 3366), (57, true, 3284), (58, true, 3366), (59, true, 3284), (60, true, 82), (61, true, 82), (62, true, 314), (64, true, 314), (65, true, 2738), (66, true, 314), (67, true, 314), (68, true, 314), (69, true, 3052), (70, true, 3366), (71, true, 314), (72, true, 2738), (73, true, 314), (74, true, 314), (75, true, 6418), (76, true, 6104), (79, true, 314), (80, true, 82), (81, true, 82), (82, true, 314), (83, true, 82), (84, true, 314), (85, true, 1410), (86, true, 1172), (87, true, 82), (88, true, 314), (89, true, 82), (90, true, 82), (91, true, 314), (92, true, 82), (93, true, 226), (94, true, 88), (95, true, 82), (96, true, 82), (97, true, 82), (98, true, 82), (99, true, 226), (100, true, 88), (101, true, 2738), (102, true, 314), (103, true, 314), (105, true, 2738), (106, true, 3366), (107, true, 314), (108, true, 940), (110, true, 1642), (111, true, 314), (112, true, 2738), (114, true, 314), (115, true, 314), (117, true, 6104), (120, true, 314), (121, true, 3052), (124, true, 3052), (126, true, 6104), (128, true, 3052), (129, true, 314), (130, true, 82), (132, true, 2582), (133, true, 82), (134, true, 732), (135, true, 2164), (136, true, 82), (137, true, 2112), (138, true, 470), (139, true, 314), (140, true, 470), (141, true, 2112), (142, true, 82), (143, true, 314), (144, true, 82), (145, true, 82), (146, true, 82), (147, true, 82), (148, true, 82), (149, true, 1291), (150, true, 235), (151, true, 3366), (152, true, 3134), (153, true, 3284), (154, true, 3134), (155, true, 3052), (156, true, 82), (157, true, 232), (158, true, 6418), (159, true, 6418), (161, true, 16666), (162, false, 9156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse67_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf135 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse67)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 4), (7, true, 10), (8, true, 6), (9, true, 10), (10, true, 6), (12, true, 10), (13, true, 10), (28, true, 10), (32, true, 4), (33, true, 6), (36, true, 8), (37, true, 2), (44, true, 4), (55, true, 10), (56, true, 10), (59, true, 10), (63, true, 66), (65, true, 10), (69, true, 10), (70, true, 10), (73, true, 10), (77, true, 8), (78, true, 2), (86, true, 4), (102, true, 10), (104, true, 20), (108, true, 2), (109, true, 2), (113, true, 10), (116, true, 10), (117, true, 4), (118, true, 4), (119, true, 2), (122, true, 10), (123, true, 10), (125, true, 2), (126, true, 12), (127, true, 10), (128, true, 10), (131, true, 4), (135, true, 4), (137, true, 4), (140, true, 4), (149, true, 2), (150, true, 3), (152, true, 10), (154, true, 10), (155, true, 10), (158, true, 20), (161, true, 30), (163, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse67_subset r hr


end ProofLab.Erdos1011N41
