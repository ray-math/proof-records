import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse279

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf558 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse279)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (13, true, 1), (15, true, 1), (17, true, 1), (18, true, 3), (21, true, 1), (23, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (30, true, 1), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 1), (38, true, 1), (40, true, 1), (41, true, 3), (44, true, 1), (46, true, 1), (47, true, 3), (50, true, 1), (51, true, 3), (54, true, 1), (56, true, 2), (57, true, 12), (58, true, 14), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 9), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 3), (68, true, 1), (69, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (76, true, 1), (77, true, 3), (79, true, 1), (81, true, 1), (82, true, 3), (84, true, 1), (85, true, 3), (87, true, 3), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 3), (95, true, 1), (96, true, 1), (97, true, 3), (98, true, 1), (99, true, 3), (100, true, 3), (101, true, 1), (104, true, 1), (105, true, 2), (106, true, 1), (107, true, 3), (109, true, 2), (110, true, 1), (113, true, 2), (115, true, 1), (116, true, 1), (117, true, 3), (119, true, 3), (120, true, 1), (121, true, 3), (123, true, 3), (124, true, 2), (125, true, 1), (126, true, 1), (128, true, 1), (129, true, 2), (130, true, 2), (131, true, 2), (133, false, 12), (134, false, 14), (135, false, 9), (136, true, 6), (137, true, 2), (138, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse279_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf559 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse279)
    (cert := [(0, true, 20), (1, true, 1), (3, true, 20), (4, true, 19), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 1), (12, true, 1), (14, true, 1), (16, true, 1), (17, true, 1), (19, true, 2), (20, true, 19), (22, true, 1), (23, true, 1), (24, true, 1), (26, true, 1), (28, true, 18), (29, true, 3), (31, true, 10), (34, true, 1), (35, true, 10), (37, true, 10), (39, true, 1), (40, true, 1), (42, true, 10), (43, true, 11), (45, true, 1), (46, true, 1), (48, true, 1), (49, true, 20), (50, true, 1), (52, true, 9), (53, true, 12), (54, true, 6), (55, true, 15), (57, true, 156), (58, true, 110), (59, true, 20), (60, true, 20), (61, true, 20), (62, true, 9), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 21), (68, true, 10), (70, true, 1), (71, true, 10), (73, true, 10), (75, true, 1), (76, true, 1), (78, true, 21), (80, true, 1), (81, true, 1), (83, true, 21), (84, true, 1), (86, true, 21), (87, true, 21), (88, true, 10), (89, true, 1), (90, true, 10), (91, true, 10), (92, true, 1), (93, true, 1), (94, true, 21), (95, true, 1), (96, true, 1), (97, true, 21), (98, true, 1), (99, true, 21), (100, true, 21), (102, true, 1), (103, true, 10), (104, true, 20), (106, true, 1), (108, true, 21), (109, true, 10), (111, true, 10), (112, true, 10), (113, true, 20), (114, true, 10), (116, true, 1), (118, true, 21), (119, true, 21), (120, true, 1), (122, true, 21), (123, true, 21), (124, true, 2), (125, true, 19), (126, true, 1), (127, true, 9), (128, true, 19), (129, true, 20), (130, true, 20), (131, true, 20), (133, false, 156), (134, false, 110), (135, false, 9), (136, true, 60), (137, true, 20), (138, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse279_subset r hr


end ProofLab.Erdos1011N41
