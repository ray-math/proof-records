import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse292

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf584 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse292)
    (cert := [(0, true, 42), (1, true, 4), (2, true, 42), (4, true, 42), (5, true, 42), (6, true, 38), (7, true, 42), (8, true, 42), (9, true, 42), (10, true, 42), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 16), (17, true, 30), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 6), (24, true, 2), (25, true, 38), (26, true, 21), (28, true, 4), (29, true, 21), (30, true, 21), (31, true, 4), (32, true, 4), (33, true, 18), (34, true, 28), (35, true, 4), (36, true, 4), (38, true, 4), (39, true, 42), (40, true, 4), (42, true, 20), (43, true, 26), (45, true, 46), (46, true, 166), (47, true, 400), (49, true, 42), (50, true, 42), (51, true, 42), (52, true, 84), (53, true, 4), (54, true, 116), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 46), (59, true, 21), (61, true, 4), (62, true, 21), (64, true, 21), (65, true, 42), (66, true, 42), (67, true, 4), (68, true, 4), (69, true, 46), (70, true, 4), (71, true, 4), (73, true, 46), (74, true, 4), (75, true, 46), (76, true, 46), (78, true, 21), (79, true, 4), (80, true, 21), (81, true, 21), (83, true, 42), (86, true, 4), (87, true, 4), (88, true, 46), (90, true, 4), (91, true, 4), (92, true, 46), (93, true, 4), (95, true, 46), (96, true, 46), (97, true, 4), (99, true, 42), (101, true, 21), (103, true, 4), (105, true, 46), (107, true, 21), (109, true, 21), (111, true, 21), (114, true, 21), (116, true, 42), (118, true, 4), (119, true, 46), (120, true, 46), (121, true, 4), (122, true, 46), (124, true, 46), (125, true, 46), (127, true, 4), (128, true, 17), (129, true, 38), (130, true, 42), (131, true, 42), (134, false, 166), (135, false, 400), (136, true, 84), (142, false, 116), (143, true, 84), (144, false, 42), (145, true, 42), (146, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse292_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf585 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(1068, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse292)
    (cert := [(2, true, 18), (3, true, 18), (6, true, 18), (7, true, 18), (9, true, 18), (10, true, 18), (18, true, 18), (25, true, 18), (27, true, 18), (29, true, 18), (30, true, 18), (34, true, 18), (37, true, 18), (41, true, 18), (44, true, 18), (46, true, 90), (47, true, 126), (48, true, 36), (58, true, 18), (60, true, 18), (63, true, 18), (64, true, 18), (65, true, 18), (69, true, 18), (72, true, 18), (75, true, 18), (76, true, 18), (77, true, 18), (80, true, 18), (82, true, 18), (84, true, 18), (85, true, 18), (89, true, 18), (92, true, 18), (94, true, 18), (96, true, 18), (98, true, 20), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 10), (104, true, 18), (106, true, 2), (107, true, 2), (108, true, 2), (110, true, 20), (111, true, 10), (112, true, 2), (113, true, 20), (115, true, 36), (117, true, 18), (119, true, 18), (120, true, 18), (122, true, 18), (123, true, 18), (125, true, 18), (126, true, 9), (129, true, 18), (130, true, 18), (131, true, 18), (132, true, 18), (134, false, 90), (135, false, 126), (143, true, 18), (144, true, 36), (145, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse292_subset r hr


end ProofLab.Erdos1011N41
