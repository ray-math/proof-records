import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse28)
    (cert := [(1, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (19, true, 3), (20, true, 3), (31, true, 6), (37, true, 6), (38, true, 6), (40, true, 3), (41, true, 3), (43, true, 6), (47, true, 6), (51, true, 6), (52, true, 6), (55, true, 21), (64, true, 6), (69, true, 6), (71, true, 6), (74, true, 6), (76, true, 6), (80, true, 3), (82, true, 3), (86, true, 6), (87, true, 6), (90, true, 6), (91, true, 5), (93, true, 1), (95, true, 6), (97, true, 6), (101, true, 3), (102, true, 3), (107, true, 6), (108, true, 6), (111, true, 4), (112, true, 7), (113, true, 1), (116, true, 3), (119, true, 3), (120, true, 1), (121, true, 2), (122, true, 1), (123, true, 1), (124, true, 7), (125, true, 4), (126, true, 7), (127, true, 3), (130, true, 12), (131, true, 6), (133, true, 6), (134, true, 6), (136, true, 6), (137, true, 6), (139, true, 6), (140, true, 3), (141, true, 3), (144, true, 3), (145, true, 3), (146, true, 3), (148, false, 18), (150, true, 3), (151, false, 39), (152, false, 3), (153, false, 39), (154, true, 3), (156, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse28_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse28)
    (cert := [(0, true, 90), (3, true, 81), (5, true, 81), (6, true, 81), (7, true, 81), (8, true, 81), (9, true, 9), (10, true, 9), (11, true, 9), (12, true, 9), (13, true, 9), (14, true, 9), (15, true, 9), (16, true, 9), (17, true, 9), (18, true, 9), (19, true, 81), (20, true, 81), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 9), (25, true, 9), (26, true, 9), (27, true, 9), (28, true, 9), (29, true, 9), (30, true, 9), (32, true, 162), (33, true, 9), (34, true, 9), (35, true, 9), (36, true, 110), (37, true, 52), (38, true, 136), (39, true, 26), (40, true, 162), (42, true, 9), (43, true, 162), (44, true, 9), (45, true, 9), (46, true, 9), (47, true, 162), (48, true, 9), (49, true, 9), (50, true, 9), (51, true, 162), (52, true, 162), (53, true, 9), (54, true, 9), (56, true, 468), (57, true, 9), (58, true, 9), (59, true, 9), (60, true, 9), (61, true, 9), (62, true, 9), (63, true, 9), (64, true, 162), (65, true, 9), (66, true, 9), (67, true, 9), (68, true, 136), (70, true, 26), (72, true, 162), (73, true, 468), (75, true, 9), (76, true, 162), (77, true, 9), (78, true, 9), (79, true, 9), (80, true, 63), (81, true, 54), (82, true, 45), (83, true, 9), (84, true, 9), (85, true, 9), (86, true, 162), (87, true, 162), (88, true, 9), (89, true, 26), (90, true, 136), (91, true, 26), (92, true, 136), (94, true, 81), (95, true, 81), (96, true, 9), (97, true, 162), (98, true, 9), (99, true, 9), (100, true, 9), (102, true, 162), (103, true, 9), (104, true, 9), (105, true, 9), (106, true, 162), (109, true, 162), (110, true, 9), (113, true, 136), (114, true, 84), (115, true, 104), (116, true, 81), (117, true, 27), (118, true, 54), (121, true, 84), (124, true, 240), (125, true, 46), (126, true, 136), (128, true, 72), (129, true, 324), (131, true, 162), (132, true, 9), (133, true, 162), (134, true, 162), (135, true, 9), (136, true, 162), (137, true, 162), (138, true, 9), (139, true, 162), (140, true, 81), (141, true, 90), (142, true, 90), (143, true, 90), (144, true, 90), (145, true, 90), (147, true, 9), (148, false, 801), (150, true, 81), (151, false, 963), (152, false, 81), (153, false, 1134), (154, true, 81), (155, false, 9), (156, true, 468), (158, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse28_subset r hr


end ProofLab.Erdos1011N41
