import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse15)
    (cert := [(1, true, 22), (3, true, 22), (7, true, 22), (8, true, 11), (9, true, 22), (10, true, 22), (11, true, 22), (12, true, 22), (23, true, 2), (24, true, 12), (35, true, 10), (36, true, 4), (40, true, 11), (42, true, 11), (45, true, 11), (48, true, 6), (49, true, 8), (53, true, 14), (59, true, 8), (60, true, 6), (61, true, 14), (66, true, 129), (71, true, 22), (75, true, 22), (79, true, 14), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 11), (89, true, 11), (90, true, 22), (91, true, 22), (93, true, 14), (99, true, 14), (104, true, 14), (106, true, 14), (109, true, 11), (112, true, 11), (115, true, 11), (117, true, 14), (123, true, 14), (127, true, 14), (129, true, 14), (132, true, 11), (133, true, 11), (135, true, 11), (137, true, 14), (138, true, 11), (139, true, 22), (145, true, 22), (147, true, 11), (149, true, 8), (150, true, 6), (152, true, 14), (156, true, 10), (157, true, 4), (160, true, 14), (164, true, 14), (167, true, 3), (168, true, 8), (170, true, 22), (171, true, 22), (173, true, 22), (174, true, 22), (179, false, 129), (180, true, 22), (182, true, 22), (183, true, 33), (184, true, 44), (185, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse15)
    (cert := [(0, true, 198), (2, true, 1980), (3, true, 3762), (4, true, 198), (5, true, 3366), (6, true, 2376), (10, true, 396), (11, true, 3762), (12, true, 3762), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 198), (17, true, 198), (18, true, 198), (19, true, 198), (20, true, 198), (21, true, 198), (22, true, 198), (23, true, 3078), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 198), (29, true, 198), (30, true, 198), (31, true, 198), (32, true, 198), (33, true, 198), (34, true, 198), (35, true, 3078), (37, true, 198), (38, true, 198), (39, true, 198), (41, true, 3762), (42, true, 3762), (43, true, 2376), (44, true, 1386), (46, true, 198), (47, true, 2736), (49, true, 342), (50, true, 198), (51, true, 198), (52, true, 198), (54, true, 3078), (55, true, 198), (56, true, 198), (57, true, 198), (58, true, 684), (59, true, 2394), (62, true, 1368), (63, true, 684), (64, true, 1026), (65, true, 3762), (67, true, 3762), (68, true, 15642), (69, true, 198), (70, true, 27018), (72, true, 198), (73, true, 198), (74, true, 198), (76, true, 198), (77, true, 198), (78, true, 198), (80, true, 3078), (81, true, 198), (82, true, 198), (83, true, 198), (87, true, 3762), (88, true, 418), (89, true, 3344), (91, true, 3762), (92, true, 198), (94, true, 3078), (95, true, 198), (96, true, 198), (97, true, 198), (98, true, 684), (100, true, 2394), (101, true, 198), (102, true, 198), (103, true, 198), (105, true, 3078), (107, true, 3078), (108, true, 198), (109, true, 1254), (110, true, 2508), (111, true, 2090), (113, true, 1672), (114, true, 3762), (116, true, 198), (118, true, 3078), (119, true, 198), (120, true, 198), (121, true, 198), (122, true, 3078), (124, true, 198), (125, true, 198), (126, true, 198), (128, true, 3078), (130, true, 3078), (131, true, 198), (132, true, 4180), (133, true, 2926), (134, true, 418), (136, true, 3078), (139, true, 2090), (140, true, 836), (141, true, 418), (142, true, 4180), (143, true, 220), (144, true, 3982), (146, true, 7524), (148, true, 198), (151, true, 3078), (153, true, 3078), (154, true, 198), (155, true, 1026), (157, true, 684), (158, true, 1368), (159, true, 342), (161, true, 2736), (162, true, 198), (163, true, 3078), (165, true, 1197), (166, true, 684), (169, true, 3960), (170, true, 1980), (171, true, 1584), (172, true, 3960), (173, true, 3960), (174, true, 3762), (175, true, 198), (176, false, 198), (178, true, 3762), (179, true, 3762), (180, false, 27018), (183, false, 3762), (184, false, 15642)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse15_subset r hr


end ProofLab.Erdos1011N41
