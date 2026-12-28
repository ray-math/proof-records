import ProofLab.Erdos1011N41S10A5L9R991J597T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse0)
    (cert := [(0, true, 768), (4, true, 318), (5, true, 192), (6, true, 704), (7, true, 224), (8, true, 90), (9, true, 288), (10, true, 192), (11, true, 226), (12, true, 418), (13, true, 418), (14, true, 254), (15, true, 164), (16, true, 96), (17, true, 96), (18, true, 64), (19, true, 192), (20, true, 192), (21, true, 736), (22, true, 32), (24, true, 480), (25, true, 32), (26, true, 32), (27, true, 418), (28, true, 8), (29, true, 102), (30, true, 288), (31, true, 28), (32, true, 8), (33, true, 8), (34, true, 34), (35, true, 384), (36, true, 160), (38, true, 418), (41, true, 64), (42, true, 418), (43, true, 418), (44, true, 120), (45, true, 412), (46, true, 6), (48, true, 254), (49, true, 164), (51, true, 96), (52, true, 96), (54, true, 64), (56, true, 2192), (57, true, 2760), (59, true, 96), (60, true, 32), (61, true, 24), (62, true, 24), (63, true, 96), (64, true, 96), (65, true, 96), (66, true, 192), (67, true, 96), (68, true, 418), (69, true, 480), (70, true, 384), (73, true, 384), (75, true, 480), (76, true, 32), (77, true, 32), (79, true, 512), (80, true, 32), (81, true, 32), (82, true, 8), (83, true, 8), (84, true, 256), (86, true, 8), (87, true, 8), (89, true, 160), (92, true, 160), (94, true, 256), (95, true, 96), (96, true, 192), (98, true, 192), (100, true, 96), (101, true, 120), (102, true, 120), (103, true, 64), (104, true, 56), (105, true, 120), (108, true, 120), (110, true, 96), (112, true, 192), (114, true, 192), (116, true, 96), (117, true, 209), (118, true, 736), (119, true, 672), (120, true, 768), (121, true, 672), (122, true, 768), (123, true, 736), (124, true, 672), (125, true, 192), (127, true, 8), (128, true, 64), (129, true, 32), (130, true, 24), (131, true, 224), (132, true, 152), (133, true, 224), (134, true, 152), (135, true, 152), (136, true, 224), (137, true, 224), (138, true, 152), (139, true, 72), (140, false, 736), (141, false, 2192), (142, false, 2760)])
    (bcert := [(1156, false, 224), (1157, false, 224), (1158, false, 224), (1160, false, 224), (1161, false, 224), (1164, false, 224), (1165, false, 72), (1166, false, 224), (1284, false, 224), (1286, false, 224), (1292, false, 224), (1294, false, 224), (1412, false, 224), (1414, false, 224), (1420, false, 224), (1422, false, 224), (1668, false, 224), (1669, false, 224), (1672, false, 224), (1673, false, 224), (1676, false, 72), (1677, false, 72)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R991J597t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 991 597 2 ++ [⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R991J597t2_sparse0)
    (cert := [(0, true, 5), (1, true, 2), (2, true, 1), (3, true, 1), (4, true, 2), (5, true, 4), (6, true, 6), (7, true, 4), (8, true, 1), (9, true, 4), (10, true, 3), (12, true, 4), (13, true, 4), (14, true, 2), (15, true, 2), (19, true, 1), (23, true, 1), (27, true, 4), (28, true, 1), (30, true, 4), (32, true, 1), (33, true, 1), (35, true, 4), (37, true, 1), (38, true, 1), (39, true, 2), (40, true, 1), (41, true, 1), (42, true, 4), (43, true, 4), (44, true, 1), (45, true, 3), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 2), (50, true, 1), (51, true, 1), (53, true, 1), (55, true, 1), (56, true, 4), (58, true, 4), (68, true, 4), (69, true, 1), (71, true, 1), (72, true, 1), (74, true, 1), (78, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (88, true, 1), (90, true, 1), (91, true, 1), (93, true, 1), (95, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (106, true, 1), (107, true, 1), (109, true, 1), (111, true, 1), (113, true, 1), (115, true, 1), (117, true, 2), (118, true, 6), (119, true, 6), (120, true, 6), (121, true, 6), (122, true, 6), (123, true, 6), (124, true, 6), (125, true, 4), (126, true, 1), (127, true, 1), (141, false, 4), (142, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R991J597t2_sparse0_subset r hr


end ProofLab.Erdos1011N41
