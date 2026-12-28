import ProofLab.Erdos1011N41S10A5L9R991J597T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse1)
    (cert := [(0, true, 8), (1, true, 1), (2, true, 2), (3, true, 5), (4, true, 3), (5, true, 4), (7, true, 8), (8, true, 6), (10, true, 3), (11, true, 5), (12, true, 6), (13, true, 6), (14, true, 5), (16, true, 6), (17, true, 6), (18, true, 4), (19, true, 2), (22, true, 1), (24, true, 1), (25, true, 6), (26, true, 1), (27, true, 5), (28, true, 1), (29, true, 1), (31, true, 1), (33, true, 6), (34, true, 1), (36, true, 3), (37, true, 2), (38, true, 1), (39, true, 1), (41, true, 6), (42, true, 6), (43, true, 1), (44, true, 2), (45, true, 3), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 4), (50, true, 1), (51, true, 1), (52, true, 1), (54, true, 1), (56, true, 6), (65, true, 3), (66, true, 3), (69, true, 1), (72, true, 1), (74, true, 1), (76, true, 1), (80, true, 1), (84, true, 1), (86, true, 1), (88, true, 1), (90, true, 1), (92, true, 1), (94, true, 1), (96, true, 1), (98, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 1), (107, true, 1), (108, true, 1), (109, true, 1), (111, true, 1), (112, true, 1), (114, true, 1), (115, true, 1), (117, true, 1), (118, true, 1), (120, true, 3), (121, true, 2), (123, true, 8), (124, true, 8), (125, true, 5), (126, true, 8), (127, true, 8), (128, true, 2), (129, true, 1), (130, true, 1), (149, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse1)
    (cert := [(0, true, 544), (6, true, 98), (7, true, 544), (8, true, 224), (9, true, 172), (11, true, 480), (13, true, 288), (14, true, 288), (15, true, 102), (16, true, 326), (17, true, 326), (18, true, 148), (19, true, 178), (20, true, 64), (21, true, 64), (22, true, 224), (23, true, 224), (24, true, 224), (25, true, 326), (26, true, 136), (27, true, 292), (28, true, 34), (29, true, 136), (30, true, 136), (32, true, 6), (33, true, 320), (34, true, 88), (35, true, 88), (36, true, 298), (37, true, 28), (40, true, 96), (41, true, 326), (42, true, 326), (43, true, 88), (45, true, 244), (46, true, 82), (48, true, 122), (49, true, 204), (50, true, 32), (51, true, 32), (53, true, 32), (55, true, 96), (57, true, 64), (58, true, 64), (59, true, 16), (60, true, 16), (61, true, 16), (62, true, 56), (63, true, 64), (64, true, 64), (65, true, 326), (67, true, 3264), (68, true, 64), (69, true, 224), (70, true, 64), (71, true, 64), (73, true, 224), (75, true, 288), (77, true, 224), (78, true, 64), (79, true, 64), (81, true, 288), (82, true, 64), (83, true, 64), (85, true, 136), (87, true, 200), (89, true, 176), (91, true, 200), (93, true, 200), (95, true, 176), (97, true, 240), (99, true, 176), (100, true, 32), (102, true, 32), (103, true, 32), (105, true, 64), (106, true, 32), (107, true, 24), (108, true, 24), (110, true, 88), (111, true, 24), (112, true, 8), (113, true, 16), (114, true, 32), (116, true, 32), (117, true, 32), (118, true, 32), (119, true, 64), (120, true, 163), (121, true, 544), (122, true, 154), (123, true, 480), (124, true, 480), (125, true, 480), (126, true, 480), (127, true, 544), (128, true, 224), (129, true, 24), (130, true, 136), (131, true, 16), (132, true, 48), (133, true, 40), (134, true, 48), (135, true, 40), (136, true, 48), (137, true, 40), (138, true, 48), (139, true, 48), (140, true, 40), (141, true, 88), (142, true, 40), (143, true, 48), (144, true, 8), (145, true, 48), (146, true, 48), (147, true, 40), (148, true, 224), (149, false, 3264)])
    (bcert := [(1156, false, 48), (1157, false, 48), (1158, false, 48), (1160, false, 48), (1161, false, 48), (1164, false, 48), (1165, false, 8), (1166, false, 48), (1284, false, 48), (1286, false, 48), (1292, false, 48), (1294, false, 48), (1412, false, 48), (1414, false, 48), (1420, false, 48), (1422, false, 48), (1668, false, 48), (1670, false, 8), (1676, false, 8), (1678, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
