import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse274

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf548 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse274)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 1), (7, true, 1), (9, true, 1), (11, true, 1), (13, true, 1), (16, true, 3), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 1), (25, true, 1), (26, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 1), (34, true, 2), (37, true, 1), (39, true, 1), (40, true, 1), (44, true, 3), (46, true, 1), (49, true, 3), (52, true, 3), (53, true, 6), (54, true, 17), (55, true, 35), (56, true, 1), (57, true, 19), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 1), (62, true, 3), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 15), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 3), (76, true, 17), (78, true, 1), (79, true, 1), (80, true, 3), (81, true, 1), (82, true, 3), (83, true, 3), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 3), (91, true, 1), (92, true, 1), (93, true, 3), (94, true, 1), (95, true, 3), (96, true, 3), (97, true, 1), (98, true, 1), (99, true, 2), (100, true, 1), (101, true, 3), (102, true, 1), (103, true, 2), (104, true, 1), (105, true, 2), (106, true, 1), (107, true, 3), (108, true, 3), (109, true, 1), (111, true, 3), (112, true, 3), (113, true, 3), (114, true, 1), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (122, false, 6), (123, false, 17), (124, false, 35), (126, true, 19), (127, true, 2), (128, true, 23), (131, false, 17)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse274_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf549 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse274)
    (cert := [(0, true, 40), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (14, true, 34), (15, true, 10), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 10), (24, true, 34), (25, true, 21), (27, true, 2), (28, true, 21), (30, true, 21), (32, true, 2), (33, true, 2), (35, true, 22), (36, true, 22), (38, true, 2), (41, true, 2), (42, true, 40), (43, true, 4), (45, true, 2), (47, true, 2), (48, true, 42), (50, true, 42), (51, true, 2), (53, true, 12), (54, true, 186), (55, true, 374), (56, true, 2), (57, true, 42), (58, true, 2), (59, true, 42), (60, true, 2), (61, true, 2), (62, true, 44), (63, true, 21), (65, true, 2), (66, true, 21), (67, true, 21), (68, true, 42), (69, true, 21), (70, true, 42), (72, true, 21), (73, true, 2), (74, true, 2), (75, true, 44), (77, true, 42), (78, true, 2), (79, true, 2), (80, true, 44), (81, true, 2), (82, true, 44), (83, true, 44), (84, true, 21), (85, true, 2), (86, true, 21), (87, true, 21), (88, true, 2), (89, true, 2), (90, true, 44), (91, true, 2), (92, true, 2), (93, true, 44), (94, true, 2), (95, true, 44), (96, true, 44), (97, true, 2), (98, true, 21), (99, true, 42), (100, true, 2), (101, true, 44), (102, true, 42), (103, true, 21), (104, true, 21), (105, true, 42), (106, true, 2), (107, true, 44), (108, true, 44), (110, true, 2), (111, true, 44), (112, true, 44), (113, true, 44), (114, true, 2), (115, true, 19), (116, true, 42), (117, true, 42), (118, true, 42), (119, true, 42), (120, true, 42), (122, false, 12), (123, false, 186), (124, false, 374), (126, true, 42), (127, true, 42), (128, true, 126), (131, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse274_subset r hr


end ProofLab.Erdos1011N41
