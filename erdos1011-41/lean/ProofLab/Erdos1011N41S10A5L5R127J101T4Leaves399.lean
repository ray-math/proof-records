import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse399

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf798 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse399)
    (cert := [(0, true, 3960), (1, true, 198), (2, true, 2376), (3, true, 1584), (4, true, 3762), (5, true, 3762), (6, true, 3762), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 198), (17, true, 3078), (18, true, 198), (19, true, 198), (20, true, 198), (21, true, 198), (22, true, 198), (23, true, 198), (24, true, 198), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 3078), (29, true, 198), (30, true, 198), (31, true, 198), (32, true, 3762), (33, true, 3762), (34, true, 2376), (35, true, 1386), (36, true, 198), (37, true, 1026), (38, true, 1368), (39, true, 684), (40, true, 198), (41, true, 198), (42, true, 198), (43, true, 2394), (44, true, 684), (45, true, 198), (46, true, 198), (47, true, 198), (48, true, 3078), (50, true, 3078), (51, true, 28800), (52, true, 3762), (53, true, 3762), (54, true, 13860), (56, true, 198), (57, true, 3762), (58, true, 198), (59, true, 198), (60, true, 198), (61, true, 198), (62, true, 198), (63, true, 198), (64, true, 3078), (65, true, 198), (66, true, 198), (67, true, 198), (68, true, 418), (69, true, 3344), (70, true, 3762), (72, true, 3762), (73, true, 198), (74, true, 3078), (75, true, 198), (76, true, 198), (77, true, 198), (78, true, 3078), (79, true, 198), (80, true, 198), (81, true, 198), (82, true, 684), (83, true, 2394), (84, true, 3078), (85, true, 198), (86, true, 3762), (87, true, 418), (88, true, 418), (89, true, 2926), (91, true, 3762), (92, true, 198), (93, true, 3078), (94, true, 198), (95, true, 198), (96, true, 198), (97, true, 3078), (98, true, 198), (99, true, 198), (100, true, 198), (101, true, 2736), (103, true, 342), (104, true, 3078), (105, true, 198), (106, true, 418), (107, true, 4180), (108, true, 2926), (109, true, 3078), (110, true, 4180), (111, true, 1254), (112, true, 836), (113, true, 1254), (114, true, 220), (115, true, 3982), (118, true, 7524), (119, true, 3762), (120, true, 198), (121, true, 684), (122, true, 2394), (124, true, 3078), (125, true, 198), (126, true, 3078), (127, true, 3078), (128, true, 198), (129, true, 1368), (130, true, 684), (131, true, 1026), (132, true, 1197), (133, true, 684), (134, true, 3960), (135, true, 3960), (136, true, 1584), (137, true, 2376), (138, true, 3960), (139, true, 3762), (140, true, 198), (141, false, 198), (143, true, 7524), (144, false, 28800), (146, false, 13860), (147, true, 3762)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse399_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf799 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse399)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (17, true, 20), (28, true, 20), (32, true, 22), (33, true, 22), (34, true, 22), (37, true, 18), (39, true, 2), (43, true, 18), (44, true, 2), (48, true, 20), (49, true, 4), (50, true, 16), (51, true, 178), (52, true, 22), (53, true, 22), (55, true, 66), (64, true, 20), (69, true, 22), (70, true, 22), (71, true, 44), (74, true, 20), (78, true, 20), (82, true, 2), (83, true, 18), (84, true, 20), (86, true, 22), (89, true, 22), (90, true, 22), (93, true, 20), (97, true, 20), (101, true, 4), (102, true, 16), (104, true, 20), (107, true, 22), (108, true, 22), (109, true, 20), (110, true, 22), (112, true, 22), (116, true, 22), (117, true, 44), (119, true, 22), (121, true, 6), (122, true, 8), (123, true, 6), (124, true, 20), (126, true, 20), (127, true, 20), (129, true, 14), (130, true, 2), (131, true, 4), (132, true, 9), (133, true, 2), (134, true, 22), (135, true, 22), (138, true, 22), (139, true, 22), (143, true, 44), (144, false, 178), (146, true, 66), (147, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse399_subset r hr


end ProofLab.Erdos1011N41
