import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse168

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf336 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse168)
    (cert := [(0, true, 36), (1, true, 18), (2, true, 72), (3, true, 72), (4, true, 216), (7, true, 234), (8, true, 234), (9, true, 234), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 234), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 234), (33, true, 18), (34, true, 18), (35, true, 18), (36, true, 234), (39, true, 234), (40, true, 108), (41, true, 126), (42, true, 18), (43, true, 234), (44, true, 18), (45, true, 18), (46, true, 18), (48, true, 234), (49, true, 18), (50, true, 18), (51, true, 18), (52, true, 234), (53, true, 234), (54, true, 18), (55, true, 900), (57, true, 18), (58, true, 18), (59, true, 18), (60, true, 18), (61, true, 234), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 234), (66, true, 18), (67, true, 18), (68, true, 18), (70, true, 234), (71, true, 78), (72, true, 156), (74, true, 234), (75, true, 18), (76, true, 234), (77, true, 18), (78, true, 18), (79, true, 18), (81, true, 234), (82, true, 18), (83, true, 18), (84, true, 18), (85, true, 234), (86, true, 234), (87, true, 18), (88, true, 104), (89, true, 130), (91, true, 104), (92, true, 130), (94, true, 234), (95, true, 18), (96, true, 234), (97, true, 18), (98, true, 18), (99, true, 18), (100, true, 234), (101, true, 18), (102, true, 18), (103, true, 18), (104, true, 234), (105, true, 234), (106, true, 18), (107, true, 26), (108, true, 156), (109, true, 260), (110, true, 26), (111, true, 234), (113, true, 182), (114, true, 26), (115, true, 260), (117, true, 8), (118, true, 242), (121, true, 468), (122, true, 234), (123, true, 18), (124, true, 234), (126, true, 234), (128, true, 18), (130, true, 234), (131, true, 234), (133, true, 18), (135, true, 234), (136, true, 117), (137, true, 180), (138, true, 180), (139, true, 252), (140, true, 252), (141, true, 252), (142, true, 234), (143, true, 18), (144, true, 234), (147, true, 234), (148, false, 2070), (149, false, 1062), (150, true, 234), (151, false, 900)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse168_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf337 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse168)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (21, true, 2), (32, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (43, true, 2), (47, true, 2), (52, true, 2), (53, true, 2), (56, true, 6), (61, true, 2), (65, true, 2), (69, true, 2), (72, true, 2), (73, true, 4), (76, true, 2), (80, true, 2), (85, true, 2), (86, true, 2), (89, true, 2), (90, true, 2), (93, true, 2), (96, true, 2), (100, true, 2), (104, true, 2), (105, true, 2), (108, true, 2), (110, true, 2), (112, true, 2), (116, true, 4), (119, true, 2), (120, true, 4), (122, true, 2), (125, true, 2), (127, true, 2), (129, true, 2), (132, true, 2), (134, true, 2), (136, true, 1), (137, true, 2), (140, true, 2), (141, true, 2), (142, true, 2), (144, true, 2), (147, true, 2), (148, false, 14), (149, false, 10), (150, true, 2), (151, true, 6), (152, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse168_subset r hr


end ProofLab.Erdos1011N41
