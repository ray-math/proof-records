import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse403

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf806 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse403)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 8), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 8), (12, true, 8), (19, true, 2), (25, true, 2), (27, true, 10), (30, true, 10), (32, true, 10), (35, true, 2), (39, true, 2), (42, true, 2), (45, true, 2), (48, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (57, true, 2), (60, true, 10), (62, true, 134), (64, true, 10), (65, true, 10), (69, true, 2), (73, true, 2), (75, true, 2), (77, true, 2), (78, true, 134), (79, true, 10), (80, true, 10), (82, true, 10), (84, true, 10), (88, true, 2), (91, true, 2), (94, true, 2), (96, true, 2), (97, true, 124), (104, true, 20), (106, true, 2), (110, true, 20), (111, true, 10), (114, true, 20), (115, true, 10), (117, true, 2), (118, true, 2), (121, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 3), (128, true, 10), (130, true, 10), (131, true, 10), (132, true, 10), (135, true, 30), (138, true, 10), (140, true, 134), (141, true, 134), (142, true, 10), (146, false, 124)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse403_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf807 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse403)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (9, true, 2), (10, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 3), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 1), (26, true, 1), (28, true, 1), (29, true, 1), (31, true, 1), (33, true, 1), (34, true, 1), (35, true, 3), (36, true, 1), (37, true, 1), (38, true, 3), (40, true, 1), (41, true, 3), (43, true, 1), (44, true, 2), (46, true, 23), (47, true, 16), (48, true, 2), (52, true, 38), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (58, true, 3), (59, true, 21), (61, true, 1), (63, true, 1), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (70, true, 3), (71, true, 1), (72, true, 1), (73, true, 3), (74, true, 1), (75, true, 3), (76, true, 3), (78, true, 2), (79, true, 1), (81, true, 1), (83, true, 1), (85, true, 2), (86, true, 1), (87, true, 1), (88, true, 3), (89, true, 1), (90, true, 1), (91, true, 3), (92, true, 1), (93, true, 3), (95, true, 3), (98, true, 2), (99, true, 22), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (105, true, 1), (106, true, 3), (107, true, 1), (108, true, 1), (109, true, 1), (112, true, 2), (113, true, 1), (116, true, 1), (117, true, 3), (118, true, 3), (119, true, 1), (120, true, 3), (122, true, 3), (124, true, 3), (127, true, 1), (129, true, 2), (130, true, 2), (131, true, 2), (132, true, 2), (134, true, 23), (135, true, 2), (136, false, 16), (140, true, 2), (144, true, 1), (146, true, 24), (147, false, 38), (148, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse403_subset r hr


end ProofLab.Erdos1011N41
