import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse44

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse44)
    (cert := [(0, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 8), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (26, true, 12), (27, true, 5), (29, true, 2), (32, true, 5), (33, true, 5), (34, true, 2), (35, true, 2), (36, true, 12), (37, true, 2), (38, true, 2), (39, true, 12), (40, true, 2), (42, true, 12), (43, true, 12), (44, true, 50), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 2), (52, true, 2), (54, true, 2), (57, true, 2), (58, true, 12), (61, true, 5), (62, true, 2), (64, true, 5), (66, true, 5), (68, true, 2), (69, true, 2), (70, true, 12), (73, true, 2), (74, true, 2), (75, true, 12), (77, true, 2), (79, true, 12), (81, true, 6), (82, true, 6), (84, true, 5), (85, true, 2), (86, true, 5), (88, true, 5), (89, true, 2), (90, true, 2), (91, true, 12), (92, true, 2), (93, true, 2), (94, true, 12), (96, true, 2), (98, true, 12), (100, true, 12), (101, true, 2), (102, true, 5), (103, true, 10), (105, true, 2), (106, true, 6), (107, true, 6), (108, true, 10), (109, true, 5), (111, true, 5), (112, true, 10), (114, true, 2), (115, true, 12), (116, true, 12), (117, true, 2), (118, true, 12), (119, true, 12), (120, true, 12), (121, true, 2), (122, true, 3), (123, true, 10), (124, true, 10), (125, true, 8), (126, true, 10), (127, true, 10), (128, true, 10), (129, false, 126), (131, true, 10), (132, false, 64), (134, true, 10), (135, true, 10), (136, true, 20), (138, true, 10), (140, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse44_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1390, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse44)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 10), (9, true, 5), (10, true, 5), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 2), (18, true, 9), (19, true, 1), (20, true, 1), (21, true, 1), (23, true, 1), (25, true, 11), (28, true, 5), (30, true, 1), (31, true, 5), (33, true, 5), (34, true, 1), (35, true, 1), (36, true, 11), (37, true, 1), (38, true, 1), (39, true, 11), (41, true, 1), (42, true, 11), (43, true, 11), (45, true, 10), (46, true, 40), (47, true, 5), (48, true, 10), (49, true, 10), (51, true, 1), (53, true, 1), (55, true, 1), (56, true, 1), (59, true, 11), (60, true, 5), (63, true, 1), (64, true, 5), (65, true, 5), (67, true, 1), (69, true, 1), (71, true, 11), (72, true, 1), (74, true, 1), (76, true, 11), (77, true, 1), (78, true, 3), (80, true, 8), (81, true, 11), (83, true, 5), (85, true, 1), (86, true, 5), (87, true, 5), (89, true, 1), (90, true, 1), (91, true, 11), (92, true, 1), (93, true, 1), (94, true, 11), (95, true, 1), (97, true, 11), (99, true, 11), (101, true, 1), (102, true, 5), (103, true, 5), (104, true, 5), (105, true, 1), (106, true, 9), (107, true, 2), (108, true, 5), (110, true, 10), (112, true, 10), (113, true, 5), (114, true, 1), (115, true, 11), (116, true, 11), (117, true, 1), (118, true, 11), (119, true, 11), (120, true, 11), (121, true, 1), (122, true, 4), (123, true, 10), (124, true, 9), (125, true, 10), (126, true, 10), (127, true, 10), (128, true, 10), (129, false, 73), (131, true, 10), (132, false, 87), (134, true, 10), (135, true, 10), (136, true, 20), (138, true, 5), (140, true, 10), (141, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse44_subset r hr


end ProofLab.Erdos1011N41
