import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse162

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf324 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse162)
    (cert := [(0, true, 70), (1, true, 70), (3, true, 70), (5, true, 60), (6, true, 70), (7, true, 10), (8, true, 70), (9, true, 70), (18, true, 28), (24, true, 14), (25, true, 14), (28, true, 40), (30, true, 40), (34, true, 40), (37, true, 28), (41, true, 14), (43, true, 14), (47, true, 28), (49, true, 28), (51, true, 42), (52, true, 70), (54, true, 70), (57, true, 70), (61, true, 28), (63, true, 40), (66, true, 10), (68, true, 30), (69, true, 40), (73, true, 28), (77, true, 28), (80, true, 28), (82, true, 28), (85, true, 40), (87, true, 40), (89, true, 40), (93, true, 28), (97, true, 28), (100, true, 28), (102, true, 28), (105, true, 30), (106, true, 30), (107, true, 20), (109, true, 30), (112, true, 28), (115, true, 10), (116, true, 70), (117, true, 30), (123, true, 10), (124, true, 30), (125, true, 30), (127, true, 10), (128, true, 40), (129, true, 10), (131, true, 28), (133, true, 28), (136, true, 28), (138, true, 28), (140, true, 28), (144, true, 5), (145, true, 28), (146, true, 2), (147, true, 70), (148, true, 70), (149, true, 70), (150, true, 70), (151, true, 70), (152, true, 70), (155, false, 280), (156, true, 70), (157, true, 70), (158, true, 70), (159, true, 70), (160, true, 42), (161, true, 70), (162, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse162_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf325 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse162)
    (cert := [(2, true, 15), (3, true, 15), (4, true, 15), (7, true, 15), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 14), (17, true, 13), (19, true, 4), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (26, true, 31), (27, true, 30), (29, true, 1), (31, true, 30), (32, true, 15), (33, true, 15), (35, true, 1), (36, true, 1), (38, true, 31), (39, true, 1), (40, true, 1), (42, true, 14), (44, true, 9), (45, true, 8), (46, true, 1), (48, true, 31), (50, true, 31), (53, true, 105), (55, true, 1), (56, true, 115), (58, true, 1), (59, true, 1), (60, true, 1), (62, true, 31), (64, true, 30), (65, true, 1), (66, true, 15), (67, true, 15), (70, true, 30), (71, true, 1), (72, true, 1), (74, true, 31), (75, true, 1), (76, true, 1), (78, true, 31), (79, true, 1), (81, true, 31), (83, true, 31), (84, true, 5), (85, true, 25), (86, true, 1), (87, true, 20), (88, true, 10), (90, true, 30), (91, true, 1), (92, true, 1), (94, true, 31), (95, true, 1), (96, true, 1), (98, true, 31), (99, true, 1), (101, true, 31), (103, true, 31), (104, true, 1), (105, true, 30), (106, true, 25), (108, true, 5), (110, true, 1), (111, true, 15), (113, true, 1), (114, true, 15), (115, true, 20), (116, true, 5), (118, true, 35), (119, true, 20), (120, true, 35), (121, true, 5), (122, true, 10), (126, true, 60), (129, true, 30), (130, true, 1), (132, true, 31), (134, true, 31), (135, true, 1), (137, true, 31), (139, true, 31), (141, true, 31), (142, true, 1), (143, true, 14), (148, true, 15), (149, true, 15), (150, true, 14), (151, true, 15), (152, true, 15), (153, false, 15), (155, true, 15), (156, false, 271), (157, false, 149), (158, false, 115), (159, false, 105)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse162_subset r hr


end ProofLab.Erdos1011N41
