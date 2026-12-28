import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse84

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf168 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse84)
    (cert := [(1, true, 48), (3, true, 50), (5, true, 50), (6, true, 2), (9, true, 50), (12, true, 50), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 4), (23, true, 48), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 18), (30, true, 34), (33, true, 25), (34, true, 2), (35, true, 25), (37, true, 25), (39, true, 2), (40, true, 2), (42, true, 14), (43, true, 38), (45, true, 2), (46, true, 2), (47, true, 38), (48, true, 14), (49, true, 2), (50, true, 42), (51, true, 10), (52, true, 42), (54, true, 10), (56, true, 438), (57, true, 222), (61, true, 50), (62, true, 2), (63, true, 50), (64, true, 50), (65, true, 50), (66, true, 50), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 52), (71, true, 25), (72, true, 2), (73, true, 25), (74, true, 25), (76, true, 2), (77, true, 2), (79, true, 52), (80, true, 2), (81, true, 2), (82, true, 52), (83, true, 2), (84, true, 52), (85, true, 52), (88, true, 25), (89, true, 2), (90, true, 25), (92, true, 50), (93, true, 25), (95, true, 2), (96, true, 2), (97, true, 52), (98, true, 2), (99, true, 2), (100, true, 52), (101, true, 2), (102, true, 52), (103, true, 52), (105, true, 50), (106, true, 2), (107, true, 50), (108, true, 25), (110, true, 2), (111, true, 52), (112, true, 25), (113, true, 25), (114, true, 25), (117, true, 25), (119, true, 50), (120, true, 50), (121, true, 50), (122, true, 2), (123, true, 52), (124, true, 52), (127, true, 2), (128, true, 52), (129, true, 52), (131, true, 6), (132, true, 46), (135, true, 2), (136, true, 23), (137, true, 50), (139, true, 50), (140, true, 48), (141, true, 50), (142, true, 50), (143, false, 438), (144, false, 222), (146, true, 100), (147, true, 50), (148, true, 50), (150, true, 50), (153, true, 50), (154, true, 100), (155, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse84_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf169 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse84)
    (cert := [(0, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 12), (11, true, 10), (13, true, 44), (14, true, 22), (15, true, 22), (21, true, 4), (22, true, 10), (28, true, 8), (31, true, 6), (32, true, 22), (35, true, 10), (36, true, 12), (38, true, 22), (41, true, 4), (44, true, 10), (47, true, 14), (50, true, 14), (53, true, 12), (55, true, 2), (56, true, 162), (58, true, 22), (59, true, 198), (60, true, 44), (70, true, 14), (71, true, 22), (73, true, 22), (75, true, 22), (78, true, 14), (82, true, 14), (84, true, 14), (86, true, 6), (87, true, 8), (88, true, 22), (91, true, 22), (94, true, 22), (97, true, 14), (100, true, 14), (102, true, 14), (104, true, 14), (107, true, 22), (109, true, 22), (111, true, 14), (114, true, 44), (115, true, 22), (116, true, 22), (118, true, 22), (120, true, 22), (123, true, 14), (125, true, 2), (126, true, 12), (128, true, 14), (130, true, 14), (131, true, 14), (133, true, 3), (134, true, 8), (137, true, 22), (138, true, 22), (139, true, 22), (140, true, 22), (141, true, 22), (142, true, 22), (143, false, 162), (144, true, 22), (145, false, 198), (147, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse84_subset r hr


end ProofLab.Erdos1011N41
