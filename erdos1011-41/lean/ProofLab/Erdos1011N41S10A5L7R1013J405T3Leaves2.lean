import ProofLab.Erdos1011N41S10A5L7R1013J405T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse2)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 6), (3, true, 4), (4, true, 2), (5, true, 2), (6, true, 8), (7, true, 6), (8, true, 1), (9, true, 6), (12, true, 3), (13, true, 3), (16, true, 5), (17, true, 4), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 2), (28, true, 2), (30, true, 2), (32, true, 2), (34, true, 2), (40, true, 2), (42, true, 2), (44, true, 2), (45, true, 2), (47, true, 6), (48, true, 6), (49, true, 6), (55, true, 2), (57, true, 2), (61, true, 2), (62, true, 2), (64, true, 3), (65, true, 4), (66, true, 3), (67, true, 3), (68, true, 1), (69, true, 5), (70, true, 12), (75, true, 6), (76, true, 2), (78, true, 6), (79, true, 2), (81, true, 2), (83, true, 2), (84, true, 6), (94, true, 2), (96, true, 2), (97, true, 2), (99, true, 2), (100, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (114, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (120, true, 2), (122, true, 2), (123, true, 2), (125, true, 2), (134, true, 2), (136, true, 2), (137, true, 2), (139, true, 2), (140, true, 2), (141, true, 3), (142, true, 2), (143, true, 8), (144, true, 8), (145, true, 8), (146, true, 8), (147, true, 8), (148, true, 8), (149, true, 2), (150, true, 2), (151, true, 2), (154, false, 4), (155, true, 12), (156, false, 12), (158, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse2)
    (cert := [(0, true, 1309), (6, true, 1309), (7, true, 935), (9, true, 935), (10, true, 19), (11, true, 185), (12, true, 560), (13, true, 560), (14, true, 170), (15, true, 522), (16, true, 579), (17, true, 579), (18, true, 560), (19, true, 560), (20, true, 605), (21, true, 545), (22, true, 530), (23, true, 204), (24, true, 170), (25, true, 170), (26, true, 170), (27, true, 170), (29, true, 204), (31, true, 204), (32, true, 204), (33, true, 204), (35, true, 170), (36, true, 170), (37, true, 170), (38, true, 34), (39, true, 136), (41, true, 204), (42, true, 204), (43, true, 204), (45, true, 204), (46, true, 1120), (48, true, 935), (49, true, 935), (50, true, 170), (51, true, 170), (52, true, 170), (53, true, 153), (54, true, 17), (56, true, 204), (58, true, 119), (59, true, 85), (60, true, 204), (62, true, 204), (63, true, 935), (64, true, 560), (65, true, 1683), (66, true, 560), (67, true, 182), (68, true, 749), (69, true, 749), (70, true, 393), (71, true, 170), (72, true, 170), (73, true, 170), (74, true, 170), (75, true, 1120), (76, true, 204), (77, true, 15), (78, true, 1105), (79, true, 204), (80, true, 119), (81, true, 85), (82, true, 204), (85, true, 170), (86, true, 170), (87, true, 170), (88, true, 170), (89, true, 170), (90, true, 170), (91, true, 85), (92, true, 85), (93, true, 170), (94, true, 204), (95, true, 204), (97, true, 204), (98, true, 204), (101, true, 204), (102, true, 204), (103, true, 204), (104, true, 204), (105, true, 170), (106, true, 170), (107, true, 170), (108, true, 170), (109, true, 170), (110, true, 170), (111, true, 170), (112, true, 170), (113, true, 204), (115, true, 204), (117, true, 204), (119, true, 204), (121, true, 204), (122, true, 204), (123, true, 204), (124, true, 204), (126, true, 170), (127, true, 170), (128, true, 170), (129, true, 170), (130, true, 68), (131, true, 51), (132, true, 51), (133, true, 34), (134, true, 170), (135, true, 17), (136, true, 187), (137, true, 204), (138, true, 204), (140, true, 204), (141, true, 560), (142, true, 189), (143, true, 1309), (144, true, 1309), (145, true, 1309), (146, true, 1309), (147, true, 1309), (148, true, 1309), (149, true, 1309), (150, true, 935), (151, true, 204), (152, true, 170), (154, false, 1683), (155, true, 1870), (156, false, 393), (157, true, 935)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse2_subset r hr


end ProofLab.Erdos1011N41
