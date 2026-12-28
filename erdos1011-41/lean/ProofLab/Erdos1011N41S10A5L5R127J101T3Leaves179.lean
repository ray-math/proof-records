import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse179

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf358 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(1289, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1385, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(1289, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1385, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse179)
    (cert := [(2, true, 18), (3, true, 18), (5, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (21, true, 15), (33, true, 15), (38, true, 18), (39, true, 18), (41, true, 18), (43, true, 9), (44, true, 3), (45, true, 3), (49, true, 3), (50, true, 9), (52, true, 3), (56, true, 15), (58, true, 15), (61, true, 21), (63, true, 18), (72, true, 15), (76, true, 18), (78, true, 18), (79, true, 18), (81, true, 15), (85, true, 15), (89, true, 15), (90, true, 15), (92, true, 18), (95, true, 18), (97, true, 18), (100, true, 15), (104, true, 9), (105, true, 6), (109, true, 15), (110, true, 15), (112, true, 20), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 10), (117, true, 15), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 20), (122, true, 10), (123, true, 2), (124, true, 20), (125, true, 36), (126, true, 18), (128, true, 15), (129, true, 15), (132, true, 15), (133, true, 12), (134, true, 3), (136, true, 15), (137, true, 6), (138, true, 3), (139, true, 18), (142, true, 18), (143, true, 18), (144, true, 18), (146, true, 18), (149, true, 18), (150, true, 18), (151, false, 54), (152, false, 132), (153, false, 21), (158, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse179_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf359 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1353, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse179)
    (cert := [(0, true, 21), (1, true, 3), (3, true, 234), (4, true, 21), (6, true, 87), (7, true, 234), (8, true, 234), (9, true, 234), (10, true, 21), (11, true, 21), (12, true, 21), (13, true, 21), (14, true, 21), (15, true, 21), (16, true, 21), (17, true, 21), (18, true, 21), (19, true, 21), (20, true, 78), (21, true, 117), (22, true, 21), (23, true, 21), (24, true, 21), (25, true, 21), (26, true, 21), (27, true, 21), (28, true, 21), (29, true, 21), (30, true, 21), (31, true, 21), (32, true, 195), (34, true, 21), (35, true, 21), (36, true, 21), (37, true, 234), (39, true, 156), (40, true, 78), (41, true, 234), (42, true, 21), (44, true, 156), (45, true, 39), (46, true, 21), (47, true, 21), (48, true, 21), (51, true, 195), (53, true, 21), (54, true, 21), (55, true, 21), (56, true, 156), (57, true, 39), (58, true, 78), (59, true, 117), (60, true, 21), (61, true, 546), (62, true, 234), (64, true, 21), (65, true, 21), (66, true, 21), (67, true, 21), (68, true, 21), (69, true, 21), (70, true, 3), (71, true, 18), (72, true, 195), (73, true, 21), (74, true, 21), (75, true, 21), (76, true, 234), (77, true, 104), (78, true, 130), (79, true, 234), (80, true, 21), (81, true, 195), (82, true, 21), (83, true, 21), (84, true, 21), (85, true, 195), (86, true, 21), (87, true, 21), (88, true, 21), (89, true, 195), (90, true, 195), (91, true, 21), (93, true, 26), (94, true, 208), (95, true, 104), (96, true, 130), (97, true, 24), (98, true, 210), (99, true, 21), (100, true, 195), (101, true, 21), (102, true, 21), (103, true, 21), (104, true, 195), (106, true, 21), (107, true, 21), (108, true, 21), (109, true, 195), (110, true, 195), (111, true, 21), (112, true, 260), (113, true, 26), (115, true, 182), (117, true, 195), (119, true, 156), (121, true, 260), (122, true, 52), (123, true, 5), (124, true, 239), (125, true, 468), (126, true, 234), (127, true, 21), (128, true, 195), (129, true, 195), (130, true, 21), (131, true, 195), (134, true, 195), (135, true, 21), (136, true, 195), (137, true, 78), (138, true, 39), (139, true, 252), (140, true, 255), (141, true, 255), (142, true, 168), (143, true, 255), (144, true, 234), (145, true, 21), (146, true, 234), (149, true, 234), (150, true, 234), (151, false, 1122), (152, false, 1905), (153, false, 546), (155, true, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse179_subset r hr


end ProofLab.Erdos1011N41
