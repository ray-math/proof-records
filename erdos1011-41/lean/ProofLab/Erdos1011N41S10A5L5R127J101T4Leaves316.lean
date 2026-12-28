import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse316

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf632 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse316)
    (cert := [(0, true, 14), (1, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (10, true, 14), (11, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (19, true, 10), (24, true, 4), (25, true, 6), (27, true, 7), (29, true, 7), (31, true, 7), (34, true, 10), (39, true, 10), (42, true, 4), (44, true, 2), (46, true, 4), (47, true, 4), (48, true, 6), (49, true, 76), (50, true, 14), (51, true, 36), (53, true, 14), (57, true, 10), (60, true, 7), (63, true, 7), (64, true, 7), (67, true, 10), (71, true, 10), (73, true, 10), (74, true, 10), (76, true, 7), (78, true, 7), (80, true, 7), (83, true, 10), (88, true, 10), (91, true, 10), (92, true, 10), (93, true, 14), (94, true, 14), (95, true, 14), (97, true, 7), (98, true, 14), (101, true, 10), (102, true, 14), (104, true, 7), (105, true, 14), (107, true, 7), (109, true, 10), (111, true, 10), (113, true, 10), (115, true, 10), (116, true, 10), (118, true, 3), (119, true, 4), (120, true, 14), (121, true, 14), (124, true, 14), (125, true, 14), (126, true, 42), (128, false, 76), (129, true, 14), (130, false, 36), (131, true, 14), (132, true, 42), (133, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse316_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf633 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse316)
    (cert := [(2, true, 12), (3, true, 12), (4, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (18, true, 5), (19, true, 17), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (25, true, 8), (26, true, 9), (27, true, 6), (28, true, 5), (29, true, 6), (30, true, 6), (32, true, 5), (33, true, 5), (35, true, 17), (36, true, 5), (37, true, 5), (38, true, 17), (40, true, 5), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 7), (47, true, 17), (49, true, 120), (50, true, 125), (51, true, 174), (52, true, 5), (53, true, 12), (54, true, 5), (55, true, 5), (56, true, 5), (58, true, 17), (59, true, 6), (61, true, 113), (62, true, 5), (63, true, 6), (64, true, 6), (65, true, 5), (66, true, 5), (68, true, 17), (69, true, 5), (70, true, 5), (71, true, 17), (72, true, 5), (73, true, 17), (74, true, 17), (75, true, 6), (77, true, 5), (79, true, 6), (80, true, 6), (81, true, 5), (82, true, 5), (84, true, 17), (85, true, 5), (86, true, 2), (87, true, 3), (88, true, 17), (89, true, 5), (90, true, 17), (92, true, 17), (93, true, 12), (94, true, 125), (95, true, 12), (96, true, 5), (98, true, 6), (99, true, 12), (100, true, 5), (101, true, 17), (102, true, 12), (103, true, 6), (105, true, 6), (106, true, 6), (107, true, 6), (108, true, 5), (110, true, 17), (111, true, 17), (112, true, 5), (113, true, 17), (114, true, 17), (116, true, 17), (117, true, 5), (118, true, 1), (122, true, 12), (123, true, 12), (124, true, 7), (125, true, 12), (128, false, 120), (129, true, 125), (130, false, 174), (131, true, 12), (132, true, 149), (134, false, 113)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse316_subset r hr


end ProofLab.Erdos1011N41
