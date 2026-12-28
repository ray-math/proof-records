import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse16)
    (cert := [(0, true, 37), (4, true, 34), (5, true, 21), (7, true, 3), (8, true, 37), (10, true, 13), (11, true, 34), (12, true, 34), (13, true, 31), (14, true, 3), (15, true, 3), (16, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 2), (23, true, 1), (24, true, 3), (25, true, 17), (26, true, 3), (28, true, 3), (29, true, 3), (30, true, 3), (31, true, 17), (32, true, 3), (33, true, 17), (35, true, 1), (36, true, 2), (37, true, 3), (40, true, 3), (42, true, 3), (44, true, 34), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 87), (56, true, 34), (57, true, 8), (59, true, 17), (60, true, 34), (61, true, 3), (63, true, 3), (64, true, 37), (65, true, 34), (66, true, 34), (67, true, 3), (68, true, 3), (69, true, 17), (70, true, 2), (71, true, 1), (72, true, 37), (73, true, 6), (74, true, 11), (75, true, 3), (76, true, 3), (79, true, 3), (81, true, 3), (84, true, 34), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (93, true, 3), (94, true, 3), (95, true, 3), (96, true, 45), (101, true, 17), (105, true, 17), (107, true, 20), (108, true, 14), (110, true, 3), (112, true, 34), (114, true, 17), (116, true, 3), (117, true, 3), (118, true, 3), (120, true, 17), (121, true, 34), (122, true, 3), (124, true, 17), (125, true, 14), (126, true, 37), (128, true, 3), (130, true, 3), (132, true, 34), (134, true, 31), (135, true, 2), (136, true, 1), (137, true, 3), (139, true, 9), (141, true, 25), (142, true, 3), (144, true, 34), (145, true, 3), (146, true, 3), (147, true, 3), (148, true, 3), (149, true, 3), (150, true, 3), (152, true, 17), (153, true, 37), (154, true, 37), (155, true, 37), (156, true, 37), (157, true, 34), (158, true, 3), (161, false, 3), (163, false, 3), (165, false, 8), (166, true, 105), (167, true, 87), (168, true, 34), (169, false, 45), (170, true, 37), (171, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse16)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 2), (4, true, 10), (5, true, 8), (6, true, 10), (9, true, 8), (10, true, 2), (11, true, 10), (12, true, 10), (13, true, 10), (17, true, 2), (25, true, 5), (27, true, 2), (31, true, 5), (34, true, 5), (38, true, 2), (39, true, 2), (41, true, 2), (43, true, 2), (45, true, 12), (56, true, 60), (58, true, 5), (62, true, 2), (66, true, 5), (69, true, 5), (73, true, 5), (77, true, 2), (78, true, 2), (80, true, 2), (82, true, 2), (83, true, 4), (84, true, 8), (97, true, 10), (98, true, 10), (99, true, 55), (100, true, 5), (102, true, 50), (103, true, 2), (104, true, 2), (106, true, 5), (107, true, 5), (108, true, 5), (109, true, 2), (111, true, 2), (113, true, 12), (115, true, 5), (119, true, 5), (120, true, 10), (123, true, 5), (125, true, 5), (127, true, 10), (129, true, 2), (131, true, 2), (132, true, 12), (133, true, 2), (134, true, 6), (136, true, 6), (138, true, 2), (140, true, 8), (141, true, 4), (143, true, 12), (151, true, 2), (152, true, 3), (154, true, 10), (156, true, 10), (157, true, 8), (166, true, 5), (168, true, 60), (169, true, 75), (170, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse16_subset r hr


end ProofLab.Erdos1011N41
